use crate::ast::*;
use crate::error::SyntaxError;
use crate::lexer::{Token, TokenKind, tokenize};

pub fn parse_document(file_name: &str, src: &str) -> Result<Document, SyntaxError> {
    let tokens = tokenize(file_name, src)?;
    let mut parser = Parser {
        file_name,
        src,
        tokens,
        pos: 0,
        auto_premise_idx: 0,
    };
    parser.parse_doc()
}

struct Parser<'a> {
    file_name: &'a str,
    src: &'a str,
    tokens: Vec<Token>,
    pos: usize,
    auto_premise_idx: usize,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().unwrap())
    }

    fn peek_n(&self, offset: usize) -> &Token {
        self.tokens
            .get(self.pos + offset)
            .unwrap_or_else(|| self.tokens.last().unwrap())
    }

    fn advance(&mut self) -> Token {
        let tok = self.peek().clone();
        if !matches!(tok.kind, TokenKind::Eof) {
            self.pos += 1;
        }
        tok
    }

    fn skip_newlines(&mut self) {
        while matches!(self.peek().kind, TokenKind::Newline | TokenKind::Semicolon) {
            self.advance();
        }
    }

    fn skip_statement_end(&mut self) {
        while matches!(
            self.peek().kind,
            TokenKind::Dot | TokenKind::Semicolon | TokenKind::Newline
        ) {
            self.advance();
        }
    }

    fn peek_word_norm(&self) -> Option<String> {
        match &self.peek().kind {
            TokenKind::Word(w) => Some(normalize_arabic(w)),
            _ => None,
        }
    }

    fn peek_n_word_norm(&self, offset: usize) -> Option<String> {
        match &self.peek_n(offset).kind {
            TokenKind::Word(w) => Some(normalize_arabic(w)),
            _ => None,
        }
    }

    fn eat_word(&mut self, expected_norm: &str) -> bool {
        if self.peek_word_norm().as_deref() == Some(expected_norm) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn eat_words(&mut self, expected: &[&str]) -> bool {
        for (i, exp) in expected.iter().enumerate() {
            if self.peek_n_word_norm(i).as_deref() != Some(*exp) {
                return false;
            }
        }
        for _ in expected {
            self.advance();
        }
        true
    }

    fn expect_colon(&mut self) -> Result<Span, SyntaxError> {
        if matches!(self.peek().kind, TokenKind::Colon) {
            Ok(self.advance().span)
        } else {
            Err(SyntaxError::parse(
                self.file_name,
                self.src,
                self.peek().span,
                "متوقع نقطتان ':' بعد العنوان أو الكلمة المفتاحية",
                "أضف ':' هنا",
            ))
        }
    }

    fn expect_bracket_term(&mut self, context: &str) -> Result<Term, SyntaxError> {
        match self.peek().kind.clone() {
            TokenKind::BracketTerm(raw) => {
                let span = self.advance().span;
                Ok(Term::new(raw, span))
            }
            _ => Err(SyntaxError::parse(
                self.file_name,
                self.src,
                self.peek().span,
                format!("متوقع مفهوم محصور بين قوسين مربعين [المفهوم] في {context}"),
                "ضع المصطلح بين [ و ]",
            )),
        }
    }

    fn read_rest_of_line_text(&mut self) -> (String, Span) {
        let start = self.peek().span.start;
        let mut end = start;
        let mut parts = Vec::new();
        while !matches!(self.peek().kind, TokenKind::Newline | TokenKind::Eof) {
            let tok = self.advance();
            end = tok.span.end;
            match tok.kind {
                TokenKind::Word(w) => parts.push(w),
                TokenKind::BracketTerm(t) => parts.push(format!("[{t}]")),
                TokenKind::QuotedString(s) => parts.push(s),
                TokenKind::Colon => parts.push(":".into()),
                TokenKind::Comma => parts.push("،".into()),
                TokenKind::Dot => parts.push(".".into()),
                TokenKind::LParen => parts.push("(".into()),
                TokenKind::RParen => parts.push(")".into()),
                TokenKind::Semicolon => parts.push("؛".into()),
                TokenKind::Newline | TokenKind::Eof => break,
            }
        }
        let text = parts
            .join(" ")
            .trim()
            .trim_end_matches('.')
            .trim()
            .to_string();
        (text, Span::new(start, end))
    }

    fn parse_doc(&mut self) -> Result<Document, SyntaxError> {
        let mut bibliography = Bibliography::default();
        let mut imports = Vec::new();
        let mut items = Vec::new();

        self.skip_newlines();
        while !matches!(self.peek().kind, TokenKind::Eof) {
            // Check bibliographic metadata headers first
            if self.try_parse_bib_or_import(&mut bibliography, &mut imports)? {
                self.skip_newlines();
                continue;
            }

            let item = self.parse_item()?;
            items.push(item);
            self.skip_statement_end();
        }

        Ok(Document {
            bibliography,
            imports,
            items,
        })
    }

    fn try_parse_bib_or_import(
        &mut self,
        bib: &mut Bibliography,
        imports: &mut Vec<ImportDecl>,
    ) -> Result<bool, SyntaxError> {
        let w0 = match self.peek_word_norm() {
            Some(w) => w,
            None => return Ok(false),
        };

        // Two-word header: `النص الأصلي:`
        if w0 == "النص"
            && self.peek_n_word_norm(1).as_deref() == Some("الاصلي")
            && matches!(self.peek_n(2).kind, TokenKind::Colon)
        {
            self.advance();
            self.advance();
            self.advance();
            let (text, span) = match self.peek().kind.clone() {
                TokenKind::QuotedString(s) => {
                    let sp = self.advance().span;
                    (s, sp)
                }
                _ => self.read_rest_of_line_text(),
            };
            bib.original_texts.push(SpannedString { text, span });
            return Ok(true);
        }

        if !matches!(self.peek_n(1).kind, TokenKind::Colon) {
            return Ok(false);
        }

        match w0.as_str() {
            "كتاب" => {
                self.advance();
                self.advance();
                let (text, _) = self.read_rest_of_line_text();
                bib.kitab = Some(text);
                Ok(true)
            }
            "المصنف" | "المؤلف" => {
                self.advance();
                self.advance();
                let (text, _) = self.read_rest_of_line_text();
                bib.musannif = Some(text);
                Ok(true)
            }
            "متن" => {
                self.advance();
                self.advance();
                let (text, _) = self.read_rest_of_line_text();
                bib.matn = Some(text);
                Ok(true)
            }
            "شرح" => {
                self.advance();
                self.advance();
                let (text, _) = self.read_rest_of_line_text();
                bib.sharh = Some(text);
                Ok(true)
            }
            "حاشية" => {
                self.advance();
                self.advance();
                let (text, _) = self.read_rest_of_line_text();
                bib.hashiya = Some(text);
                Ok(true)
            }
            "اطار" => {
                self.advance();
                self.advance();
                let (text, sp) = self.read_rest_of_line_text();
                let norm = normalize_arabic(&text).to_uppercase();
                let fk = match norm.as_str() {
                    "K" | "ك" => FrameKind::K,
                    "T" | "ت" | "انعكاسي" => FrameKind::T,
                    "K4" | "ك4" | "متعدي" | "متعد" => FrameKind::K4,
                    "S4" | "س4" => FrameKind::S4,
                    "S5" | "س5" => FrameKind::S5,
                    _ => {
                        return Err(SyntaxError::parse(
                            self.file_name,
                            self.src,
                            sp,
                            format!("إطار موجه غير معروف '{text}'؛ المتاح: K, T, K4, S4, S5"),
                            "استخدم أحد الأطر: K أو T أو K4 أو S4 أو S5",
                        ));
                    }
                };
                bib.frame = Some(fk);
                Ok(true)
            }
            "استيراد" => {
                let start = self.advance().span;
                self.advance(); // :
                let (path, end_span) = match self.peek().kind.clone() {
                    TokenKind::QuotedString(s) | TokenKind::BracketTerm(s) => {
                        let sp = self.advance().span;
                        (s, sp)
                    }
                    _ => {
                        let (_, sp) = self.read_rest_of_line_text();
                        let raw_slice = self.src[sp.start..sp.end]
                            .trim()
                            .trim_end_matches('.')
                            .trim()
                            .to_string();
                        (raw_slice, sp)
                    }
                };
                imports.push(ImportDecl {
                    path,
                    span: start.merge(end_span),
                });
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn parse_item(&mut self) -> Result<Item, SyntaxError> {
        let start = self.peek().span;
        let w0 = self.peek_word_norm();

        match w0.as_deref() {
            Some("مسالة") => {
                self.advance();
                let name = self.expect_bracket_term("عنوان المسألة")?;
                let _ = if matches!(self.peek().kind, TokenKind::Colon) {
                    Some(self.advance().span)
                } else {
                    None
                };
                Ok(Item::Masalah {
                    span: start.merge(name.span),
                    name,
                })
            }
            Some("ذات") | Some("فرد") => {
                self.advance();
                if matches!(self.peek().kind, TokenKind::Colon) {
                    self.advance();
                }
                let entity = self.expect_bracket_term("تصريح الذات")?;
                let kind = if self.eat_word("من") {
                    Some(self.expect_bracket_term("نوع الذات")?)
                } else {
                    None
                };
                let end = kind.as_ref().map(|k| k.span).unwrap_or(entity.span);
                Ok(Item::EntityDecl {
                    entity,
                    kind,
                    span: start.merge(end),
                })
            }
            Some("حد") | Some("تعريف") => self.parse_definition(None),
            Some("تقسيم") => self.parse_partition(None),
            Some("قاعدة") if self.peek_n_word_norm(1).as_deref() == Some("علاقة") => {
                self.parse_relation_rule(None)
            }
            Some("فرض") if self.peek_n_word_norm(1).as_deref() == Some("الخلف") => {
                self.parse_qiyas_khulf(None)
            }
            Some("السبر") => self.parse_sabr_wa_taqsim(None),
            Some("تحقيق") | Some("منع") | Some("نقض") | Some("فحص") | Some("تقييد") => {
                self.parse_directive()
            }
            Some("مقدمة") => self.parse_labeled_premise(),
            Some("دعوى") | Some("مطلوب") | Some("نتيجة") => self.parse_labeled_claim(),
            _ => {
                // Bare formula becomes an auto-labeled premise
                let formula = self.parse_formula()?;
                self.auto_premise_idx += 1;
                let span = formula.span();
                let label = Term::new(format!("مقدمة_{}", self.auto_premise_idx), span);
                Ok(Item::Premise {
                    label,
                    formula,
                    dependencies: Vec::new(),
                    span,
                })
            }
        }
    }

    fn parse_optional_dependencies(&mut self) -> Result<Vec<Term>, SyntaxError> {
        // Optional `(بناء على [أ]، [ب])` or `بناء على [أ]، [ب]`
        let mut deps = Vec::new();
        let in_parens = if matches!(self.peek().kind, TokenKind::LParen)
            && self.peek_n_word_norm(1).as_deref() == Some("بناء")
        {
            self.advance();
            true
        } else {
            false
        };

        if self.eat_words(&["بناء", "على"]) || self.eat_words(&["تعتمد", "على"]) {
            loop {
                deps.push(self.expect_bracket_term("المقدمات المعتمدة")?);
                if matches!(self.peek().kind, TokenKind::Comma) || self.eat_word("و") {
                    if matches!(self.peek().kind, TokenKind::Comma) {
                        self.advance();
                        let _ = self.eat_word("و");
                    }
                    continue;
                }
                break;
            }
            if in_parens && matches!(self.peek().kind, TokenKind::RParen) {
                self.advance();
            }
        }
        Ok(deps)
    }

    fn parse_labeled_premise(&mut self) -> Result<Item, SyntaxError> {
        let start = self.advance().span; // مقدمة
        let label = self.expect_bracket_term("تسمية المقدمة")?;
        let dependencies = self.parse_optional_dependencies()?;
        self.expect_colon()?;

        // A labeled premise can wrap a definition, partition, relation rule, khulf, or formula!
        match self.peek_word_norm().as_deref() {
            Some("حد") | Some("تعريف") => self.parse_definition(Some(label)),
            Some("تقسيم") => self.parse_partition(Some(label)),
            Some("قاعدة") if self.peek_n_word_norm(1).as_deref() == Some("علاقة") => {
                self.parse_relation_rule(Some(label))
            }
            Some("فرض") if self.peek_n_word_norm(1).as_deref() == Some("الخلف") => {
                self.parse_qiyas_khulf(Some(label))
            }
            Some("السبر") => self.parse_sabr_wa_taqsim(Some(label)),
            _ => {
                let formula = self.parse_formula()?;
                let span = start.merge(formula.span());
                Ok(Item::Premise {
                    label,
                    formula,
                    dependencies,
                    span,
                })
            }
        }
    }

    fn parse_labeled_claim(&mut self) -> Result<Item, SyntaxError> {
        let start = self.advance().span; // دعوى | مطلوب | نتيجة
        let label = self.expect_bracket_term("تسمية الدعوى")?;
        let dependencies = self.parse_optional_dependencies()?;
        self.expect_colon()?;
        let formula = self.parse_formula()?;
        let span = start.merge(formula.span());
        Ok(Item::Claim {
            label,
            formula,
            dependencies,
            span,
        })
    }

    fn parse_definition(&mut self, outer_label: Option<Term>) -> Result<Item, SyntaxError> {
        let start = self.advance().span; // حدّ | تعريف
        let label = if outer_label.is_some() {
            outer_label
        } else if matches!(self.peek().kind, TokenKind::BracketTerm(_))
            && matches!(self.peek_n(1).kind, TokenKind::Colon)
        {
            Some(self.expect_bracket_term("تسمية الحد")?)
        } else {
            None
        };
        self.expect_colon()?;
        let definiendum = self.expect_bracket_term("المعرَّف في الحد")?;
        // Expect `هو` (and optional `ما`)
        if !self.eat_word("هو") && !self.eat_word("هي") {
            return Err(SyntaxError::parse(
                self.file_name,
                self.src,
                self.peek().span,
                "متوقع 'هو' أو 'هي' بعد المعرَّف في الحدّ",
                "مثال: حدّ: [واجب الوجود] هو ما ليس بـ[ممكن الوجود].",
            ));
        }
        let _ = self.eat_word("ما");
        let (definiens, end) = self.parse_concept_expr()?;
        Ok(Item::Definition {
            label,
            definiendum,
            definiens,
            span: start.merge(end),
        })
    }

    fn parse_disjunction_kind_in_parens(&mut self) -> Result<DisjunctionKind, SyntaxError> {
        if !matches!(self.peek().kind, TokenKind::LParen) {
            return Ok(DisjunctionKind::Haqiqiyya);
        }
        self.advance(); // (
        let kind = self.parse_disjunction_kind_words()?;
        if matches!(self.peek().kind, TokenKind::RParen) {
            self.advance();
        }
        Ok(kind)
    }

    fn parse_disjunction_kind_words(&mut self) -> Result<DisjunctionKind, SyntaxError> {
        if self.eat_words(&["منفصلة", "حقيقية"]) || self.eat_word("حقيقية") {
            Ok(DisjunctionKind::Haqiqiyya)
        } else if self.eat_words(&["مانعة", "جمع"]) {
            Ok(DisjunctionKind::ManiatJam)
        } else if self.eat_words(&["مانعة", "خلو"]) {
            Ok(DisjunctionKind::ManiatKhuluw)
        } else {
            Err(SyntaxError::parse(
                self.file_name,
                self.src,
                self.peek().span,
                "نوع منفصلة غير معروف؛ المتاح: (منفصلة حقيقية) أو (مانعة جمع) أو (مانعة خلو)",
                "نوع المنفصلة هنا",
            ))
        }
    }

    fn parse_partition(&mut self, outer_label: Option<Term>) -> Result<Item, SyntaxError> {
        let start = self.advance().span; // تقسيم
        let label = if outer_label.is_some() {
            outer_label
        } else if matches!(self.peek().kind, TokenKind::BracketTerm(_)) {
            Some(self.expect_bracket_term("تسمية التقسيم")?)
        } else {
            None
        };
        let disj_kind = self.parse_disjunction_kind_in_parens()?;
        self.expect_colon()?;
        if !self.eat_word("كل") {
            return Err(SyntaxError::parse(
                self.file_name,
                self.src,
                self.peek().span,
                "متوقع السور 'كل' بعد 'تقسيم (...):'",
                "مثال: تقسيم (منفصلة حقيقية): كل [موجود] إما [واجب الوجود] وإما [ممكن الوجود].",
            ));
        }
        let domain = self.expect_bracket_term("المقسم في التقسيم")?;
        if !self.eat_word("اما") {
            return Err(SyntaxError::parse(
                self.file_name,
                self.src,
                self.peek().span,
                "متوقع 'إما' لذكر أقسام التقسيم",
                "أضف 'إما [القسم الأول] وإما [القسم الثاني]'",
            ));
        }
        let mut branches = vec![self.expect_bracket_term("القسم الأول")?];
        while self.eat_word("واما") || self.eat_words(&["و", "اما"]) || self.eat_word("او") {
            branches.push(self.expect_bracket_term("قسم في التقسيم")?);
        }
        let (modality, mod_span) = self.parse_optional_modality(Modality::Necessary);
        let end = mod_span.unwrap_or_else(|| branches.last().unwrap().span);
        Ok(Item::Partition {
            label,
            disj_kind,
            domain,
            branches,
            modality,
            span: start.merge(end),
        })
    }

    fn parse_relation_rule(&mut self, outer_label: Option<Term>) -> Result<Item, SyntaxError> {
        let start = self.advance().span; // قاعدة
        self.advance(); // علاقة
        let label = if outer_label.is_some() {
            outer_label
        } else if matches!(self.peek().kind, TokenKind::BracketTerm(_)) {
            Some(self.expect_bracket_term("تسمية قاعدة العلاقة")?)
        } else {
            None
        };
        if !matches!(self.peek().kind, TokenKind::LParen) {
            return Err(SyntaxError::parse(
                self.file_name,
                self.src,
                self.peek().span,
                "متوقع خاصية العلاقة بين قوسين مثل (تعدّي) أو (لا انعكاس) أو (لا تماثل)",
                "أضف (تعدّي) أو نحوها",
            ));
        }
        self.advance(); // (
        let property = if self.eat_word("تعدي") || self.eat_word("تعد") {
            RelationProperty::Transitive
        } else if self.eat_words(&["لا", "انعكاس"]) {
            RelationProperty::Irreflexive
        } else if self.eat_words(&["لا", "تماثل"]) {
            RelationProperty::Asymmetric
        } else if self.eat_word("انعكاس") {
            RelationProperty::Reflexive
        } else if self.eat_word("تماثل") {
            RelationProperty::Symmetric
        } else if self.eat_word("وحدانية") {
            RelationProperty::Functional
        } else if self.eat_word("تضمين") {
            RelationProperty::SubRelation
        } else if self.eat_word("استلزام") || self.eat_word("ثبات") {
            RelationProperty::Rigid
        } else {
            return Err(SyntaxError::parse(
                self.file_name,
                self.src,
                self.peek().span,
                "خاصية علاقة غير معروفة",
                "المتاح: تعدّي، لا انعكاس، لا تماثل، انعكاس، تماثل، وحدانية، تضمين، ثبات",
            ));
        };
        if matches!(self.peek().kind, TokenKind::RParen) {
            self.advance();
        }
        self.expect_colon()?;
        let relation = self.expect_bracket_term("اسم العلاقة")?;
        let target_relation = if property == RelationProperty::SubRelation {
            let _ = self.eat_word("الى") || self.eat_word("تستلزم") || self.eat_word("يستلزم");
            Some(self.expect_bracket_term("العلاقة المستلزمة")?)
        } else {
            None
        };
        let end = target_relation
            .as_ref()
            .map(|t| t.span)
            .unwrap_or(relation.span);
        Ok(Item::RelationRule {
            label,
            property,
            relation,
            target_relation,
            span: start.merge(end),
        })
    }

    fn parse_qiyas_khulf(&mut self, label: Option<Term>) -> Result<Item, SyntaxError> {
        let start = self.advance().span; // فرض
        self.advance(); // الخلف
        self.expect_colon()?;
        let assumption = self.parse_formula()?;
        let _ = self.eat_word("يلزم") || self.eat_word("فيلزم");
        let _ = self.eat_word("محال") || self.eat_word("المحال");
        let absurdity = if matches!(self.peek().kind, TokenKind::LParen) {
            self.advance();
            let f = self.parse_formula()?;
            if matches!(self.peek().kind, TokenKind::RParen) {
                self.advance();
            }
            f
        } else if self.eat_word("وهو") {
            self.parse_formula()?
        } else {
            // Default absurdity marker: `assumption ∧ ¬assumption`
            Formula::Conjunction {
                left: Box::new(assumption.clone()),
                right: Box::new(Formula::Negation {
                    inner: Box::new(assumption.clone()),
                    span: assumption.span(),
                }),
                span: assumption.span(),
            }
        };
        let _ = self.eat_words(&["فبطل", "الفرض"]) || self.eat_words(&["فبطل", "التقدير"]);
        let conclusion = if self.eat_word("فتعين") || self.eat_word("فثبت") {
            self.parse_formula()?
        } else {
            Formula::Negation {
                inner: Box::new(assumption.clone()),
                span: assumption.span(),
            }
        };
        let span = start.merge(conclusion.span());
        Ok(Item::QiyasKhulf {
            label,
            assumption,
            absurdity,
            conclusion,
            span,
        })
    }

    fn parse_sabr_wa_taqsim(&mut self, label: Option<Term>) -> Result<Item, SyntaxError> {
        let start = self.advance().span; // السبر
        let _ = self.eat_word("والتقسيم") || self.eat_words(&["و", "التقسيم"]);
        self.expect_colon()?;
        let mut alternatives = Vec::new();
        if self.eat_word("اما") {
            alternatives.push(self.parse_formula()?);
            while self.eat_word("واما") || self.eat_words(&["و", "اما"]) {
                alternatives.push(self.parse_formula()?);
            }
        }
        let mut refuted = Vec::new();
        while self.eat_word("بطل") || self.eat_word("وبطل") || self.eat_words(&["و", "بطل"]) {
            refuted.push(self.parse_formula()?);
        }
        if !self.eat_word("فتعين") && !self.eat_word("فثبت") {
            return Err(SyntaxError::parse(
                self.file_name,
                self.src,
                self.peek().span,
                "متوقع 'فتعين' أو 'فثبت' للنتيجة المتبقية في السبر والتقسيم",
                "أضف 'فتعين ...'",
            ));
        }
        let remaining = self.parse_formula()?;
        let span = start.merge(remaining.span());
        Ok(Item::SabrWaTaqsim {
            label,
            alternatives,
            refuted,
            remaining,
            span,
        })
    }

    fn parse_directive(&mut self) -> Result<Item, SyntaxError> {
        let start = self.peek().span;
        let w0 = self.peek_word_norm().unwrap_or_default();
        match w0.as_str() {
            "تحقيق" => {
                self.advance();
                let target = self.expect_bracket_term("أمر التحقيق")?;
                let span = start.merge(target.span);
                Ok(Item::Directive {
                    directive: DirectiveKind::Tahqiq { target },
                    span,
                })
            }
            "منع" => {
                self.advance();
                let premise = self.expect_bracket_term("أمر المنع")?;
                let claim = if self.eat_word("عن") || self.eat_word("في") {
                    Some(self.expect_bracket_term("الدعوى الممنوعة")?)
                } else {
                    None
                };
                let end = claim.as_ref().map(|c| c.span).unwrap_or(premise.span);
                Ok(Item::Directive {
                    directive: DirectiveKind::Man { premise, claim },
                    span: start.merge(end),
                })
            }
            "نقض" => {
                self.advance();
                let target = self.expect_bracket_term("أمر النقض")?;
                let span = start.merge(target.span);
                Ok(Item::Directive {
                    directive: DirectiveKind::Naqd { target },
                    span,
                })
            }
            "فحص" => {
                self.advance();
                if self.eat_word("الاتساق") {
                    Ok(Item::Directive {
                        directive: DirectiveKind::FahsItisaq,
                        span: start.merge(self.tokens[self.pos - 1].span),
                    })
                } else if self.eat_word("المصادرة") {
                    let claim = if self.eat_word("على") || self.eat_word("في") {
                        Some(self.expect_bracket_term("الدعوى في فحص المصادرة")?)
                    } else {
                        None
                    };
                    let end = claim
                        .as_ref()
                        .map(|c| c.span)
                        .unwrap_or(self.tokens[self.pos - 1].span);
                    Ok(Item::Directive {
                        directive: DirectiveKind::FahsMusadara { claim },
                        span: start.merge(end),
                    })
                } else {
                    Err(SyntaxError::parse(
                        self.file_name,
                        self.src,
                        self.peek().span,
                        "متوقع 'الاتساق' أو 'المصادرة' بعد 'فحص'",
                        "استخدم: فحص الاتساق. أو فحص المصادرة.",
                    ))
                }
            }
            "تقييد" => {
                self.advance();
                let premise = self.expect_bracket_term("المقدمة المقيدة")?;
                let claim = if self.eat_word("عن") || self.eat_word("في") {
                    Some(self.expect_bracket_term("الدعوى")?)
                } else {
                    None
                };
                if !self.eat_word("ب") {
                    return Err(SyntaxError::parse(
                        self.file_name,
                        self.src,
                        self.peek().span,
                        "متوقع 'بـ:' بعد المقدمة في أمر التقييد",
                        "مثال: تقييد [المقدمة] بـ: ...",
                    ));
                }
                if matches!(self.peek().kind, TokenKind::Colon) {
                    self.advance();
                }
                let qualification = if self.peek_word_norm().as_deref() == Some("قاعدة")
                    && self.peek_n_word_norm(1).as_deref() == Some("علاقة")
                {
                    let Item::RelationRule {
                        property,
                        relation,
                        target_relation,
                        span: rspan,
                        ..
                    } = self.parse_relation_rule(None)?
                    else {
                        unreachable!()
                    };
                    Formula::RelationRuleFormula {
                        property,
                        relation,
                        target_relation,
                        span: rspan,
                    }
                } else {
                    self.parse_formula()?
                };
                let span = start.merge(qualification.span());
                Ok(Item::Directive {
                    directive: DirectiveKind::Taqyid {
                        premise,
                        qualification,
                        claim,
                    },
                    span,
                })
            }
            _ => Err(SyntaxError::parse(
                self.file_name,
                self.src,
                self.peek().span,
                "أمر مناظرة غير معروف",
                "الأوامر المدعومة: تحقيق، منع، نقض، فحص الاتساق، فحص المصادرة، تقييد",
            )),
        }
    }

    fn parse_formula(&mut self) -> Result<Formula, SyntaxError> {
        let mut lhs = self.parse_atomic_or_structured_formula()?;

        // Support explicit formula conjunction via `، و` or `و (`
        loop {
            if matches!(self.peek().kind, TokenKind::Comma)
                && self.peek_n_word_norm(1).as_deref() == Some("و")
            {
                self.advance(); // ,
                self.advance(); // و
                let rhs = self.parse_atomic_or_structured_formula()?;
                let span = lhs.span().merge(rhs.span());
                lhs = Formula::Conjunction {
                    left: Box::new(lhs),
                    right: Box::new(rhs),
                    span,
                };
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_atomic_or_structured_formula(&mut self) -> Result<Formula, SyntaxError> {
        let start = self.peek().span;
        let w0 = self.peek_word_norm();

        // Parenthesized formula: `(<Formula>) (modality)?`
        if matches!(self.peek().kind, TokenKind::LParen) {
            self.advance();
            let inner = self.parse_formula()?;
            if !matches!(self.peek().kind, TokenKind::RParen) {
                return Err(SyntaxError::parse(
                    self.file_name,
                    self.src,
                    self.peek().span,
                    "قوس غير مغلق ')' في القضية",
                    "أغلق القوس هنا",
                ));
            }
            let rparen = self.advance().span;
            if let Some((modality, mspan)) = self.try_parse_modality() {
                return Ok(Formula::Modal {
                    modality,
                    inner: Box::new(inner),
                    span: start.merge(mspan),
                });
            }
            let _ = rparen;
            return Ok(inner);
        }

        match w0.as_deref() {
            // `لكن <Formula>` (Exceptional / استثنائية)
            Some("لكن") => {
                self.advance();
                let inner = self.parse_formula()?;
                let span = start.merge(inner.span());
                Ok(Formula::Exception {
                    inner: Box::new(inner),
                    span,
                })
            }
            // `ليس (...)` or `بطل (...)`
            Some("ليس")
                if matches!(self.peek_n(1).kind, TokenKind::LParen)
                    || self.peek_n_word_norm(1).as_deref() == Some("صحيحا") =>
            {
                self.advance();
                let _ = self.eat_word("صحيحا") || self.eat_word("بصحيح");
                let _ = self.eat_word("ان");
                let inner = self.parse_atomic_or_structured_formula()?;
                let span = start.merge(inner.span());
                Ok(Formula::Negation {
                    inner: Box::new(inner),
                    span,
                })
            }
            // `إذا <A> لزم <B> (modality)?`
            Some("اذا") => {
                self.advance();
                let _ = self.eat_word("كان");
                let antecedent = self.parse_formula()?;
                if !self.eat_word("لزم") && !self.eat_word("فيلزم") && !self.eat_word("كان") {
                    return Err(SyntaxError::parse(
                        self.file_name,
                        self.src,
                        self.peek().span,
                        "متوقع 'لزم' أو 'فيلزم' لربط المقدم بالتالي في الشرطية المتصلة",
                        "مثال: إذا <المقدم> لزم <التالي> بالضرورة.",
                    ));
                }
                let consequent = self.parse_formula()?;
                let (modality, mspan) = self.parse_optional_modality(Modality::Necessary);
                let end = mspan.unwrap_or_else(|| consequent.span());
                Ok(Formula::Conditional {
                    antecedent: Box::new(antecedent),
                    consequent: Box::new(consequent),
                    modality,
                    span: start.merge(end),
                })
            }
            // `كلما كان الشيء <C1> كان <C2> (modality)?`
            // OR relational: `كلما كان [ذات] [علاقة] [مفهوم] كان [نتيجة] (modality)?`
            Some("كلما") => self.parse_kullama(),
            // `منفصلة (...): إما ... وإما ...` or `إما ... وإما ...`
            Some("منفصلة") => {
                self.advance();
                let kind = self.parse_disjunction_kind_in_parens()?;
                if matches!(self.peek().kind, TokenKind::Colon) {
                    self.advance();
                }
                self.parse_disjunction_body(start, Some(kind))
            }
            Some("اما") => self.parse_disjunction_body(start, None),
            // `ينحصر [C] في واحد (modality)?`
            Some("ينحصر") => {
                self.advance();
                let concept = self.expect_bracket_term("المفهوم في قضية الوحدانية")?;
                let _ = self.eat_word("في");
                let _ = self.eat_word("واحد");
                let (modality, mspan) = self.parse_optional_modality(Modality::Necessary);
                let end = mspan.unwrap_or(concept.span);
                Ok(Formula::Unique {
                    concept,
                    modality,
                    span: start.merge(end),
                })
            }
            // `يوجد ...`
            Some("يوجد") => {
                self.advance();
                let (concept, end_c) = self.parse_concept_expr()?;
                let (modality, mspan) = self.parse_optional_modality(Modality::Actual);
                let end = mspan.unwrap_or(end_c);
                Ok(Formula::Existential {
                    negated: false,
                    concept,
                    modality,
                    span: start.merge(end),
                })
            }
            // `لا يوجد ...` or `لا شيء من ...`
            Some("لا") => {
                if self.peek_n_word_norm(1).as_deref() == Some("يوجد") {
                    self.advance(); // لا
                    self.advance(); // يوجد
                    // Check `لا يوجد أكثر من [C] واحد`
                    if self.eat_words(&["اكثر", "من"]) {
                        let concept = self.expect_bracket_term("المفهوم في قضية الوحدانية")?;
                        let _ = self.eat_word("واحد");
                        let (modality, mspan) = self.parse_optional_modality(Modality::Necessary);
                        let end = mspan.unwrap_or(concept.span);
                        return Ok(Formula::Unique {
                            concept,
                            modality,
                            span: start.merge(end),
                        });
                    }
                    let (concept, end_c) = self.parse_concept_expr()?;
                    let (modality, mspan) = self.parse_optional_modality(Modality::Necessary);
                    let end = mspan.unwrap_or(end_c);
                    Ok(Formula::Existential {
                        negated: true,
                        concept,
                        modality,
                        span: start.merge(end),
                    })
                } else if self.peek_n_word_norm(1).as_deref() == Some("شيء")
                    && self.peek_n_word_norm(2).as_deref() == Some("من")
                {
                    self.advance(); // لا
                    self.advance(); // شيء
                    self.advance(); // من
                    self.parse_categorical_rest(start, Quantifier::No)
                } else {
                    Err(SyntaxError::parse(
                        self.file_name,
                        self.src,
                        self.peek().span,
                        "صياغة نفي غير مكتملة بعد 'لا'",
                        "استخدم: لا شيء من [أ] [ب]، أو لا يوجد [أ].",
                    ))
                }
            }
            // `كل [S] <P>`
            Some("كل") => {
                self.advance();
                self.parse_categorical_rest(start, Quantifier::Every)
            }
            // `بعض [S] <P>`
            Some("بعض") => {
                self.advance();
                self.parse_categorical_rest(start, Quantifier::Some)
            }
            // `ليس بعض [S] <P>`
            Some("ليس") if self.peek_n_word_norm(1).as_deref() == Some("بعض") => {
                self.advance();
                self.advance();
                self.parse_categorical_rest(start, Quantifier::NotSome)
            }
            // Named individual proposition: `[العالم] ...`
            _ if matches!(self.peek().kind, TokenKind::BracketTerm(_)) => {
                let entity = self.expect_bracket_term("الموضوع الشخصي")?;
                // Check distinctness / identity: `[A] مغاير لـ [B]` / `[A] مطابق لـ [B]`
                if self.eat_word("مغاير") || self.eat_word("يغاير") {
                    let _ = self.eat_word("ل");
                    let right = self.expect_bracket_term("الذات المغايرة")?;
                    let (modality, mspan) = self.parse_optional_modality(Modality::Necessary);
                    let end = mspan.unwrap_or(right.span);
                    return Ok(Formula::DistinctEntities {
                        left: entity,
                        right,
                        negated: false,
                        modality,
                        span: start.merge(end),
                    });
                }
                if self.eat_word("مطابق") || self.eat_word("يطابق") || self.eat_word("يساوي") {
                    let _ = self.eat_word("ل");
                    let right = self.expect_bracket_term("الذات المطابقة")?;
                    let (modality, mspan) = self.parse_optional_modality(Modality::Necessary);
                    let end = mspan.unwrap_or(right.span);
                    return Ok(Formula::DistinctEntities {
                        left: entity,
                        right,
                        negated: true,
                        modality,
                        span: start.merge(end),
                    });
                }

                // Check negated/affirmative relational singular:
                // `[الكلام الأزلي] [يخبر بـ] [المضمون] بالضرورة`
                // `[الكلام الأزلي] لا [يخبر بـ] [المضمون] بالضرورة`
                // Distinguish from `[الواجب] لا [يعلم] بعض [كاذب]` (which is a Singular with ConceptExpr::HasRelation)
                let saved = self.pos;
                let negated = self.eat_word("لا") || self.eat_word("ليس");
                if matches!(self.peek().kind, TokenKind::BracketTerm(_))
                    && matches!(self.peek_n(1).kind, TokenKind::BracketTerm(_))
                {
                    let relation = self.expect_bracket_term("العلاقة")?;
                    let object = self.expect_bracket_term("المتعلّق")?;
                    let (modality, mspan) = self.parse_optional_modality(Modality::Actual);
                    let end = mspan.unwrap_or(object.span);
                    return Ok(Formula::RelationalSingular {
                        subject: entity,
                        relation,
                        object,
                        negated,
                        modality,
                        span: start.merge(end),
                    });
                }
                // Backtrack and parse as Singular with ConceptExpr
                self.pos = saved;
                let _ = self.eat_word("هو") || self.eat_word("هي") || self.eat_word("يكون");
                let (predicate, end_p) = self.parse_concept_expr()?;
                let (modality, mspan) = self.parse_optional_modality(Modality::Actual);
                let end = mspan.unwrap_or(end_p);
                Ok(Formula::Singular {
                    entity,
                    predicate,
                    modality,
                    span: start.merge(end),
                })
            }
            _ => Err(SyntaxError::parse(
                self.file_name,
                self.src,
                self.peek().span,
                "لم أتعرف على بداية القضية المنطقية",
                "ابدأ بسور (كل / لا شيء من / بعض / يوجد) أو ذات [اسم] أو شرطية (إذا / كلما / إما)",
            )),
        }
    }

    fn parse_kullama(&mut self) -> Result<Formula, SyntaxError> {
        let start = self.advance().span; // كلما
        let _ = self.eat_word("كان");

        // Form 1: `كلما كان الشيء <C1> كان <C2> (modality)?`
        if self.eat_word("الشيء") || self.eat_word("الموجود") {
            let (antecedent, _) = self.parse_concept_expr()?;
            if !self.eat_word("كان") && !self.eat_word("لزم") {
                return Err(SyntaxError::parse(
                    self.file_name,
                    self.src,
                    self.peek().span,
                    "متوقع 'كان' بعد المقدم في 'كلما كان الشيء ... كان ...'",
                    "أضف 'كان [التالي]'",
                ));
            }
            let (consequent, end_c) = self.parse_concept_expr()?;
            let (modality, mspan) = self.parse_optional_modality(Modality::Necessary);
            let end = mspan.unwrap_or(end_c);
            return Ok(Formula::UniversalConditional {
                antecedent,
                consequent,
                modality,
                span: start.merge(end),
            });
        }

        // Form 2: Relational universal implication:
        // `كلما كان [الكلام الأزلي] [يخبر بـ] [مضمون] كان [صادق] بالضرورة.`
        // OR `كلما [يخبر بـ] [الكلام الأزلي] [مضمون] كان [صادق] بالضرورة.`
        // OR `كلما كان (كل)? [S] [Rel] [O] كان [Result] بالضرورة.`
        let is_universal_subj = self.eat_word("كل");
        let t1 = self.expect_bracket_term("موضوع الشرطية العلائقية")?;
        let t2 = self.expect_bracket_term("العلاقة في الشرطية العلائقية")?;
        let _ = self.eat_word("ب");
        let t3 = self.expect_bracket_term("متعلّق العلاقة في الشرطية العلائقية")?;
        if !self.eat_word("كان") && !self.eat_word("لزم") {
            return Err(SyntaxError::parse(
                self.file_name,
                self.src,
                self.peek().span,
                "متوقع 'كان' أو 'لزم' قبل التالي في جملة 'كلما'",
                "أضف 'كان [المفهوم]'",
            ));
        }
        // Optional repetition of object concept or pronoun `المتعلّق` / `هو`
        let _ = self.eat_word("هو") || self.eat_word("ذلك");
        let (consequent, end_c) = self.parse_concept_expr()?;
        let (modality, mspan) = self.parse_optional_modality(Modality::Necessary);
        let end = mspan.unwrap_or(end_c);

        let (subject_filter, fixed_subject) = if is_universal_subj {
            (Some(t1), None)
        } else {
            (None, Some(t1))
        };

        Ok(Formula::RelationalImplication {
            subject_filter,
            fixed_subject,
            relation: t2,
            object_filter: t3,
            consequent,
            modality,
            span: start.merge(end),
        })
    }

    fn parse_disjunction_body(
        &mut self,
        start: Span,
        explicit_kind: Option<DisjunctionKind>,
    ) -> Result<Formula, SyntaxError> {
        if !self.eat_word("اما") {
            return Err(SyntaxError::parse(
                self.file_name,
                self.src,
                self.peek().span,
                "متوقع 'إما' في الشرطية المنفصلة",
                "مثال: إما <قضية1> وإما <قضية2>.",
            ));
        }
        let mut branches = vec![self.parse_atomic_or_structured_formula()?];
        while self.eat_word("واما") || self.eat_words(&["و", "اما"]) {
            branches.push(self.parse_atomic_or_structured_formula()?);
        }
        let kind = match explicit_kind {
            Some(k) => k,
            None => self.parse_disjunction_kind_in_parens()?,
        };
        let (modality, mspan) = self.parse_optional_modality(Modality::Necessary);
        let end = mspan.unwrap_or_else(|| branches.last().unwrap().span());
        Ok(Formula::Disjunction {
            kind,
            branches,
            modality,
            span: start.merge(end),
        })
    }

    fn parse_categorical_rest(
        &mut self,
        start: Span,
        quantifier: Quantifier,
    ) -> Result<Formula, SyntaxError> {
        let subject = self.expect_bracket_term("موضوع القضية الحملية")?;
        let _ = self.eat_word("هو") || self.eat_word("يكون") || self.eat_word("فهو");
        let (predicate, end_p) = self.parse_concept_expr()?;
        let default_mod = match quantifier {
            Quantifier::Every | Quantifier::No => Modality::Necessary,
            Quantifier::Some | Quantifier::NotSome => Modality::Actual,
        };
        let (modality, mspan) = self.parse_optional_modality(default_mod);
        let end = mspan.unwrap_or(end_p);
        Ok(Formula::Categorical {
            quantifier,
            subject,
            predicate,
            modality,
            span: start.merge(end),
        })
    }

    fn parse_concept_expr(&mut self) -> Result<(ConceptExpr, Span), SyntaxError> {
        let (mut lhs, mut span) = self.parse_concept_primary()?;
        loop {
            if self.eat_word("و") {
                let (rhs, rspan) = self.parse_concept_primary()?;
                span = span.merge(rspan);
                lhs = ConceptExpr::And(Box::new(lhs), Box::new(rhs));
            } else if self.eat_word("وليس") || self.eat_word("وغير") || self.eat_word("ولا") {
                let _ = self.eat_word("ب");
                let (rhs, rspan) = self.parse_concept_primary()?;
                span = span.merge(rspan);
                lhs = ConceptExpr::And(Box::new(lhs), Box::new(ConceptExpr::Not(Box::new(rhs))));
            } else if self.eat_word("او") {
                let (rhs, rspan) = self.parse_concept_primary()?;
                span = span.merge(rspan);
                lhs = ConceptExpr::Or(Box::new(lhs), Box::new(rhs));
            } else {
                break;
            }
        }
        Ok((lhs, span))
    }

    fn parse_concept_primary(&mut self) -> Result<(ConceptExpr, Span), SyntaxError> {
        let start = self.peek().span;
        // Negated concept: `ليس بـ[P]` / `ليس [P]` / `غير [P]` / `لا [P]` / `ما ليس بـ[P]`
        let _ = self.eat_word("ما");
        let negated = self.eat_word("ليس") || self.eat_word("غير") || self.eat_word("لا");
        let _ = self.eat_word("ب");

        // Parenthesized concept
        if matches!(self.peek().kind, TokenKind::LParen) {
            self.advance();
            let (inner, _) = self.parse_concept_expr()?;
            let end = if matches!(self.peek().kind, TokenKind::RParen) {
                self.advance().span
            } else {
                start
            };
            let expr = if negated {
                ConceptExpr::Not(Box::new(inner))
            } else {
                inner
            };
            return Ok((expr, start.merge(end)));
        }

        // Handle `له [مرجّح]` shorthand as relation `[له]` targeting some `[مرجّح]`
        if self.eat_word("له") {
            let rel_span = self.tokens[self.pos - 1].span;
            let obj = self.expect_bracket_term("المتعلق بعد 'له'")?;
            let mut distinct_from_self = false;
            let mut end = obj.span;
            if self.eat_words(&["مغاير", "له"]) || self.eat_words(&["مغاير", "لنفسه"]) {
                distinct_from_self = true;
                end = self.tokens[self.pos - 1].span;
            }
            return Ok((
                ConceptExpr::HasRelation {
                    relation: Term::new("له", rel_span),
                    quantifier: RelQuantifier::Some,
                    object: obj,
                    distinct_from_self,
                    negated,
                },
                start.merge(end),
            ));
        }

        let term = self.expect_bracket_term("المحمول أو العلاقة")?;

        // Check if this bracket term is a RELATION followed by `نفسه` / `بعض [O]` / `كل [O]` / `[Entity]`
        if self.eat_word("نفسه") || self.eat_word("ذاته") {
            let end = self.tokens[self.pos - 1].span;
            return Ok((
                ConceptExpr::RelSelf {
                    relation: term,
                    negated,
                },
                start.merge(end),
            ));
        }

        if self.eat_word("بعض") {
            let obj = self.expect_bracket_term("متعلق العلاقة الجزئي")?;
            let mut distinct_from_self = false;
            let mut end = obj.span;
            if self.eat_words(&["مغاير", "له"])
                || self.eat_words(&["مغاير", "لنفسه"])
                || self.eat_words(&["غير", "نفسه"])
            {
                distinct_from_self = true;
                end = self.tokens[self.pos - 1].span;
            }
            return Ok((
                ConceptExpr::HasRelation {
                    relation: term,
                    quantifier: RelQuantifier::Some,
                    object: obj,
                    distinct_from_self,
                    negated,
                },
                start.merge(end),
            ));
        }

        if self.eat_word("كل") {
            let obj = self.expect_bracket_term("متعلق العلاقة الكلي")?;
            let mut distinct_from_self = false;
            let mut end = obj.span;
            if self.eat_words(&["مغاير", "له"]) || self.eat_words(&["مغاير", "لنفسه"]) {
                distinct_from_self = true;
                end = self.tokens[self.pos - 1].span;
            }
            return Ok((
                ConceptExpr::HasRelation {
                    relation: term,
                    quantifier: RelQuantifier::Every,
                    object: obj,
                    distinct_from_self,
                    negated,
                },
                start.merge(end),
            ));
        }

        // Two consecutive bracket terms `[علاقة] [ذات]` (e.g., `[مغاير لـ] [مجموع الممكنات]`)
        if matches!(self.peek().kind, TokenKind::BracketTerm(_)) {
            let entity = self.expect_bracket_term("الذات المتعلقة بالعلاقة")?;
            let end = entity.span;
            return Ok((
                ConceptExpr::RelToEntity {
                    relation: term,
                    entity,
                    negated,
                },
                start.merge(end),
            ));
        }

        let end = term.span;
        let expr = if negated {
            ConceptExpr::Not(Box::new(ConceptExpr::Atom(term)))
        } else {
            ConceptExpr::Atom(term)
        };
        Ok((expr, start.merge(end)))
    }

    fn try_parse_modality(&mut self) -> Option<(Modality, Span)> {
        let start = self.peek().span;
        if self.eat_word("بالضرورة") || self.eat_word("ضرورة") {
            Some((Modality::Necessary, start))
        } else if self.eat_words(&["بالامكان", "العام"]) {
            let end = self.tokens[self.pos - 1].span;
            Some((Modality::GeneralPossible, start.merge(end)))
        } else if self.eat_words(&["بالامكان", "الخاص"]) {
            let end = self.tokens[self.pos - 1].span;
            Some((Modality::SpecialPossible, start.merge(end)))
        } else if self.eat_word("بالفعل") {
            Some((Modality::Actual, start))
        } else if self.eat_word("دائما") {
            Some((Modality::Perpetual, start))
        } else if self.eat_word("بالامتناع") || self.eat_word("امتناعا") {
            Some((Modality::Impossible, start))
        } else {
            None
        }
    }

    fn parse_optional_modality(&mut self, default: Modality) -> (Modality, Option<Span>) {
        match self.try_parse_modality() {
            Some((m, sp)) => (m, Some(sp)),
            None => (default, None),
        }
    }
}
