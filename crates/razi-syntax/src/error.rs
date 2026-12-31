use miette::{Diagnostic, NamedSource, SourceSpan};
use thiserror::Error;

use crate::ast::Span;

#[derive(Debug, Error, Diagnostic, Clone)]
pub enum SyntaxError {
    #[error("خطأ نحوي في نص المنطق (.mntq): {message}")]
    #[diagnostic(
        code(razi::syntax::parse_error),
        help("تحقق من صياغة القضية المنطقية والأقواس المربعة [المفهوم] وعلامة الوقف (.) في نهاية الجملة.")
    )]
    Parse {
        message: String,
        #[source_code]
        src: NamedSource<String>,
        #[label("{label}")]
        span: SourceSpan,
        label: String,
    },

    #[error("قوس مفهوم غير مغلق '[' في السطر")]
    #[diagnostic(
        code(razi::syntax::unclosed_bracket),
        help("أغلق اسم المفهوم أو الذات بالقوس المقابل ']' مثل: [واجب الوجود].")
    )]
    UnclosedBracket {
        #[source_code]
        src: NamedSource<String>,
        #[label("يبدأ المفهوم هنا دون إغلاق")]
        span: SourceSpan,
    },

    #[error("نص أصلي غير مغلق بعلامة التنصيص '»' أو '\"'")]
    #[diagnostic(
        code(razi::syntax::unclosed_quote),
        help("أغلق الاقتباس النصي بعلامة '»' أو '\"'.")
    )]
    UnclosedQuote {
        #[source_code]
        src: NamedSource<String>,
        #[label("يبدأ الاقتباس هنا")]
        span: SourceSpan,
    },
}

impl SyntaxError {
    pub fn parse(
        file_name: impl AsRef<str>,
        source: impl Into<String>,
        span: Span,
        message: impl Into<String>,
        label: impl Into<String>,
    ) -> Self {
        Self::Parse {
            message: message.into(),
            src: NamedSource::new(file_name, source.into()),
            span: span.into(),
            label: label.into(),
        }
    }
}
