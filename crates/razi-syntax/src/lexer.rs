use crate::ast::Span;
use crate::error::SyntaxError;
use miette::NamedSource;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    /// `[واجب الوجود]`
    BracketTerm(String),
    /// `«...»` or `"..."`
    QuotedString(String),
    /// Any Arabic/Latin identifier or keyword word
    Word(String),
    /// `:`
    Colon,
    /// `.` or `۔`
    Dot,
    /// `,` or `،`
    Comma,
    /// `;` or `؛`
    Semicolon,
    /// `(`
    LParen,
    /// `)`
    RParen,
    /// Newline (significant for bibliographic lines & statement recovery)
    Newline,
    /// End of input
    Eof,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

pub fn tokenize(file_name: &str, src: &str) -> Result<Vec<Token>, SyntaxError> {
    let mut tokens = Vec::new();
    let mut iter = src.char_indices().peekable();

    while let Some((idx, ch)) = iter.next() {
        match ch {
            // Horizontal whitespace
            ' ' | '\t' | '\r' | '\u{00A0}' | '\u{200F}' | '\u{200E}' => continue,
            '\n' => {
                tokens.push(Token {
                    kind: TokenKind::Newline,
                    span: Span::new(idx, idx + 1),
                });
            }
            // Comments: `# ...`, `// ...`, `-- ...`
            '#' => {
                while let Some(&(_, c)) = iter.peek() {
                    if c == '\n' {
                        break;
                    }
                    iter.next();
                }
            }
            '/' if matches!(iter.peek(), Some(&(_, '/'))) => {
                iter.next();
                while let Some(&(_, c)) = iter.peek() {
                    if c == '\n' {
                        break;
                    }
                    iter.next();
                }
            }
            '-' if matches!(iter.peek(), Some(&(_, '-'))) => {
                iter.next();
                while let Some(&(_, c)) = iter.peek() {
                    if c == '\n' {
                        break;
                    }
                    iter.next();
                }
            }
            ':' => tokens.push(Token {
                kind: TokenKind::Colon,
                span: Span::new(idx, idx + ch.len_utf8()),
            }),
            '.' | '۔' => tokens.push(Token {
                kind: TokenKind::Dot,
                span: Span::new(idx, idx + ch.len_utf8()),
            }),
            ',' | '،' => tokens.push(Token {
                kind: TokenKind::Comma,
                span: Span::new(idx, idx + ch.len_utf8()),
            }),
            ';' | '؛' => tokens.push(Token {
                kind: TokenKind::Semicolon,
                span: Span::new(idx, idx + ch.len_utf8()),
            }),
            '(' => tokens.push(Token {
                kind: TokenKind::LParen,
                span: Span::new(idx, idx + 1),
            }),
            ')' => tokens.push(Token {
                kind: TokenKind::RParen,
                span: Span::new(idx, idx + 1),
            }),
            '[' => {
                let start = idx;
                let mut content = String::new();
                let mut closed = false;
                let mut end = idx + 1;
                for (c_idx, c) in iter.by_ref() {
                    if c == ']' {
                        closed = true;
                        end = c_idx + 1;
                        break;
                    }
                    content.push(c);
                }
                if !closed {
                    return Err(SyntaxError::UnclosedBracket {
                        src: NamedSource::new(file_name, src.to_string()),
                        span: Span::new(start, src.len()).into(),
                    });
                }
                tokens.push(Token {
                    kind: TokenKind::BracketTerm(content.trim().to_string()),
                    span: Span::new(start, end),
                });
            }
            '«' | '"' => {
                let closing = if ch == '«' { '»' } else { '"' };
                let start = idx;
                let mut content = String::new();
                let mut closed = false;
                let mut end = idx + ch.len_utf8();
                for (c_idx, c) in iter.by_ref() {
                    if c == closing {
                        closed = true;
                        end = c_idx + c.len_utf8();
                        break;
                    }
                    content.push(c);
                }
                if !closed {
                    return Err(SyntaxError::UnclosedQuote {
                        src: NamedSource::new(file_name, src.to_string()),
                        span: Span::new(start, src.len()).into(),
                    });
                }
                tokens.push(Token {
                    kind: TokenKind::QuotedString(content),
                    span: Span::new(start, end),
                });
            }
            _ => {
                let start = idx;
                let mut word = String::new();
                word.push(ch);
                let mut end = idx + ch.len_utf8();
                while let Some(&(next_idx, next_ch)) = iter.peek() {
                    if is_delimiter(next_ch) {
                        break;
                    }
                    word.push(next_ch);
                    end = next_idx + next_ch.len_utf8();
                    iter.next();
                }
                tokens.push(Token {
                    kind: TokenKind::Word(word),
                    span: Span::new(start, end),
                });
            }
        }
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: Span::new(src.len(), src.len()),
    });
    Ok(tokens)
}

fn is_delimiter(c: char) -> bool {
    matches!(
        c,
        ' ' | '\t'
            | '\r'
            | '\n'
            | '\u{00A0}'
            | '\u{200F}'
            | '\u{200E}'
            | ':'
            | '.'
            | '۔'
            | ','
            | '،'
            | ';'
            | '؛'
            | '('
            | ')'
            | '['
            | ']'
            | '«'
            | '»'
            | '"'
            | '#'
    )
}
