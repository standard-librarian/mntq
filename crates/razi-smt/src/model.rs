use std::collections::BTreeMap;
use serde::{Deserialize, Serialize};

/// Minimal parsed S-expression tree for Z3/cvc5 SMT-LIB2 responses.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SExpr {
    Atom(String),
    List(Vec<SExpr>),
}

pub fn parse_sexprs(input: &str) -> Vec<SExpr> {
    let mut tokens = Vec::new();
    let mut cur = String::new();
    let mut in_quotes = false;
    let mut chars = input.chars().peekable();

    while let Some(c) = chars.next() {
        if in_quotes {
            cur.push(c);
            if c == '"' {
                in_quotes = false;
                tokens.push(cur.clone());
                cur.clear();
            }
            continue;
        }
        match c {
            ';' => {
                while let Some(&nc) = chars.peek() {
                    if nc == '\n' {
                        break;
                    }
                    chars.next();
                }
            }
            '(' | ')' => {
                if !cur.is_empty() {
                    tokens.push(cur.clone());
                    cur.clear();
                }
                tokens.push(c.to_string());
            }
            '"' => {
                if !cur.is_empty() {
                    tokens.push(cur.clone());
                    cur.clear();
                }
                in_quotes = true;
                cur.push(c);
            }
            c if c.is_whitespace() => {
                if !cur.is_empty() {
                    tokens.push(cur.clone());
                    cur.clear();
                }
            }
            _ => cur.push(c),
        }
    }
    if !cur.is_empty() {
        tokens.push(cur);
    }

    let mut pos = 0;
    let mut out = Vec::new();
    while pos < tokens.len() {
        if let Some(expr) = parse_one(&tokens, &mut pos) {
            out.push(expr);
        } else {
            break;
        }
    }
    out
}

fn parse_one(tokens: &[String], pos: &mut usize) -> Option<SExpr> {
    let tok = tokens.get(*pos)?;
    if tok == "(" {
        *pos += 1;
        let mut items = Vec::new();
        while let Some(t) = tokens.get(*pos) {
            if t == ")" {
                *pos += 1;
                break;
            }
            if let Some(item) = parse_one(tokens, pos) {
                items.push(item);
            } else {
                break;
            }
        }
        Some(SExpr::List(items))
    } else if tok == ")" {
        *pos += 1;
        None
    } else {
        *pos += 1;
        Some(SExpr::Atom(tok.clone()))
    }
}

/// A finite Kripke model extracted from Z3/cvc5 `(get-value ...)` output.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FiniteKripkeModel {
    pub num_worlds: usize,
    pub num_entities: usize,
    /// Alethic accessibility relation `[w1][w2] -> bool`
    pub acc: Vec<Vec<bool>>,
    /// Temporal/perpetual accessibility relation `[w1][w2] -> bool` (`دائماً`)
    pub temp: Vec<Vec<bool>>,
    /// Map from entity SMT name (`e_0`) -> domain index `0..num_entities`
    pub entity_assignments: BTreeMap<String, usize>,
    /// Map from predicate SMT name (`P_0`) -> `[world][entity] -> bool`
    pub predicates: BTreeMap<String, Vec<Vec<bool>>>,
    /// Map from relation SMT name (`R_0`) -> `[world][e1][e2] -> bool`
    pub relations: BTreeMap<String, Vec<Vec<Vec<bool>>>>,
    /// Raw SMT-LIB2 script that produced this model (for full auditability)
    pub smt_script: String,
}

impl FiniteKripkeModel {
    pub fn from_get_value_sexpr(
        expr: &SExpr,
        num_worlds: usize,
        num_entities: usize,
        smt_script: String,
    ) -> Self {
        let mut acc = vec![vec![true; num_worlds]; num_worlds];
        let mut temp = vec![vec![false; num_worlds]; num_worlds];
        for (i, row) in temp.iter_mut().enumerate() {
            row[i] = true;
        }
        let mut entity_assignments = BTreeMap::new();
        let mut predicates: BTreeMap<String, Vec<Vec<bool>>> = BTreeMap::new();
        let mut relations: BTreeMap<String, Vec<Vec<Vec<bool>>>> = BTreeMap::new();

        if let SExpr::List(pairs) = expr {
            for pair in pairs {
                if let SExpr::List(items) = pair {
                    if items.len() != 2 {
                        continue;
                    }
                    let key = &items[0];
                    let val = &items[1];
                    match key {
                        SExpr::Atom(ename) => {
                            if let SExpr::Atom(dval) = val {
                                if let Some(idx) = parse_index(dval, 'd') {
                                    entity_assignments.insert(ename.clone(), idx);
                                }
                            }
                        }
                        SExpr::List(app) => {
                            if app.len() == 3 {
                                if let (
                                    SExpr::Atom(fname),
                                    SExpr::Atom(a1),
                                    SExpr::Atom(a2),
                                    SExpr::Atom(bstr),
                                ) = (&app[0], &app[1], &app[2], val)
                                {
                                    if fname == "acc" {
                                        if let (Some(w1), Some(w2)) =
                                            (parse_index(a1, 'w'), parse_index(a2, 'w'))
                                        {
                                            if w1 < num_worlds && w2 < num_worlds {
                                                acc[w1][w2] = bstr == "true";
                                            }
                                        }
                                    } else if fname == "temp" {
                                        if let (Some(w1), Some(w2)) =
                                            (parse_index(a1, 'w'), parse_index(a2, 'w'))
                                        {
                                            if w1 < num_worlds && w2 < num_worlds {
                                                temp[w1][w2] = bstr == "true";
                                            }
                                        }
                                    } else if let (Some(w), Some(d)) =
                                        (parse_index(a1, 'w'), parse_index(a2, 'd'))
                                    {
                                        let table = predicates.entry(fname.clone()).or_insert_with(
                                            || vec![vec![false; num_entities]; num_worlds],
                                        );
                                        if w < num_worlds && d < num_entities {
                                            table[w][d] = bstr == "true";
                                        }
                                    }
                                }
                            } else if app.len() == 4 {
                                if let (
                                    SExpr::Atom(rname),
                                    SExpr::Atom(wstr),
                                    SExpr::Atom(d1str),
                                    SExpr::Atom(d2str),
                                    SExpr::Atom(bstr),
                                ) = (&app[0], &app[1], &app[2], &app[3], val)
                                {
                                    if let (Some(w), Some(d1), Some(d2)) = (
                                        parse_index(wstr, 'w'),
                                        parse_index(d1str, 'd'),
                                        parse_index(d2str, 'd'),
                                    ) {
                                        let table = relations.entry(rname.clone()).or_insert_with(
                                            || {
                                                vec![
                                                    vec![vec![false; num_entities]; num_entities];
                                                    num_worlds
                                                ]
                                            },
                                        );
                                        if w < num_worlds && d1 < num_entities && d2 < num_entities
                                        {
                                            table[w][d1][d2] = bstr == "true";
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        FiniteKripkeModel {
            num_worlds,
            num_entities,
            acc,
            temp,
            entity_assignments,
            predicates,
            relations,
            smt_script,
        }
    }
}

fn parse_index(s: &str, prefix: char) -> Option<usize> {
    s.strip_prefix(prefix)?.parse::<usize>().ok()
}
