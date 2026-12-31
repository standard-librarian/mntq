use std::collections::HashMap;
use std::sync::Arc;

use razi_ir::{KripkeModule, analyze_dawr, lower_single_document};
use razi_lean::emit_formula_lean;
use razi_syntax::{Span, SyntaxError, parse_document};
use tokio::sync::RwLock;
use tower_lsp::jsonrpc::Result;
use tower_lsp::lsp_types::*;
use tower_lsp::{Client, LanguageServer, LspService, Server};

#[derive(Debug)]
struct DocState {
    text: String,
    module: Option<KripkeModule>,
}

pub struct RaziLspBackend {
    client: Client,
    docs: Arc<RwLock<HashMap<Url, DocState>>>,
}

impl RaziLspBackend {
    pub fn new(client: Client) -> Self {
        Self {
            client,
            docs: Arc::new(RwLock::new(HashMap::new())),
        }
    }

    async fn analyze_and_publish(&self, uri: Url, text: String) {
        let file_name = uri
            .path_segments()
            .and_then(|mut s| s.next_back())
            .unwrap_or("document.mntq")
            .to_string();

        let mut diagnostics = Vec::new();
        let mut lowered = None;

        match parse_document(&file_name, &text) {
            Ok(doc) => {
                let module = lower_single_document(&file_name, &file_name, &doc);
                let dawr = analyze_dawr(&module);
                for cyc in &dawr.cycles {
                    diagnostics.push(Diagnostic {
                        range: Range::new(Position::new(0, 0), Position::new(0, 1)),
                        severity: Some(DiagnosticSeverity::WARNING),
                        code: Some(NumberOrString::String("razi::dawr".into())),
                        source: Some("razi-lsp".into()),
                        message: cyc.arabic_message.clone(),
                        ..Default::default()
                    });
                }
                lowered = Some(module);
            }
            Err(err) => {
                let (span, msg) = extract_error_span_and_msg(&err);
                let range = span_to_lsp_range(&text, span);
                diagnostics.push(Diagnostic {
                    range,
                    severity: Some(DiagnosticSeverity::ERROR),
                    code: Some(NumberOrString::String("razi::syntax".into())),
                    source: Some("razi-lsp".into()),
                    message: msg,
                    ..Default::default()
                });
            }
        }

        self.docs.write().await.insert(
            uri.clone(),
            DocState {
                text,
                module: lowered,
            },
        );

        self.client
            .publish_diagnostics(uri, diagnostics, None)
            .await;
    }
}

#[tower_lsp::async_trait]
impl LanguageServer for RaziLspBackend {
    async fn initialize(&self, _: InitializeParams) -> Result<InitializeResult> {
        Ok(InitializeResult {
            server_info: Some(ServerInfo {
                name: "razi-lsp".into(),
                version: Some(env!("CARGO_PKG_VERSION").into()),
            }),
            capabilities: ServerCapabilities {
                text_document_sync: Some(TextDocumentSyncCapability::Kind(
                    TextDocumentSyncKind::FULL,
                )),
                hover_provider: Some(HoverProviderCapability::Simple(true)),
                document_symbol_provider: Some(OneOf::Left(true)),
                ..Default::default()
            },
        })
    }

    async fn initialized(&self, _: InitializedParams) {
        self.client
            .log_message(
                MessageType::INFO,
                "razi-lsp ready — محرك اللغة لملفات المنطق العربي (.mntq)",
            )
            .await;
    }

    async fn shutdown(&self) -> Result<()> {
        Ok(())
    }

    async fn did_open(&self, params: DidOpenTextDocumentParams) {
        self.analyze_and_publish(params.text_document.uri, params.text_document.text)
            .await;
    }

    async fn did_change(&self, params: DidChangeTextDocumentParams) {
        if let Some(change) = params.content_changes.into_iter().next_back() {
            self.analyze_and_publish(params.text_document.uri, change.text)
                .await;
        }
    }

    async fn did_close(&self, params: DidCloseTextDocumentParams) {
        self.docs.write().await.remove(&params.text_document.uri);
    }

    async fn hover(&self, params: HoverParams) -> Result<Option<Hover>> {
        let uri = &params.text_document_position_params.text_document.uri;
        let pos = params.text_document_position_params.position;

        let docs = self.docs.read().await;
        let Some(state) = docs.get(uri) else {
            return Ok(None);
        };
        let Some(module) = &state.module else {
            return Ok(None);
        };

        let offset = lsp_pos_to_byte_offset(&state.text, pos);

        for a in &module.assertions {
            if offset >= a.span.start && offset <= a.span.end {
                let kripke = a.formula.pretty_kripke(module);
                let mut wc = 0;
                let lean = emit_formula_lean(module, &a.formula, "F.w0", &mut wc);
                let md = format!(
                    "### {} — `{}`\n\n**صيغة كريبكي الموجهة (Kripke Modal FOL):**\n```text\n{}\n```\n\n**معاينة Lean 4 (`Razi.Core`):**\n```lean\n{}\n```",
                    a.kind.arabic_name(),
                    a.arabic_label,
                    kripke,
                    lean
                );
                return Ok(Some(Hover {
                    contents: HoverContents::Markup(MarkupContent {
                        kind: MarkupKind::Markdown,
                        value: md,
                    }),
                    range: Some(span_to_lsp_range(&state.text, a.span)),
                }));
            }
        }

        for c in &module.claims {
            if offset >= c.span.start && offset <= c.span.end {
                let kripke = c.formula.pretty_kripke(module);
                let mut wc = 0;
                let lean = emit_formula_lean(module, &c.formula, "F.w0", &mut wc);
                let md = format!(
                    "### دعوى / مطلوب — `{}`\n\n**صيغة كريبكي الموجهة:**\n```text\n{}\n```\n\n**معاينة Lean 4:**\n```lean\n{}\n```",
                    c.arabic_label, kripke, lean
                );
                return Ok(Some(Hover {
                    contents: HoverContents::Markup(MarkupContent {
                        kind: MarkupKind::Markdown,
                        value: md,
                    }),
                    range: Some(span_to_lsp_range(&state.text, c.span)),
                }));
            }
        }

        Ok(None)
    }

    async fn document_symbol(
        &self,
        params: DocumentSymbolParams,
    ) -> Result<Option<DocumentSymbolResponse>> {
        let docs = self.docs.read().await;
        let Some(state) = docs.get(&params.text_document.uri) else {
            return Ok(None);
        };
        let Some(module) = &state.module else {
            return Ok(None);
        };

        let mut syms = Vec::new();
        for a in &module.assertions {
            let range = span_to_lsp_range(&state.text, a.span);
            #[allow(deprecated)]
            syms.push(DocumentSymbol {
                name: format!("{}: {}", a.kind.arabic_name(), a.arabic_label),
                detail: Some(a.formula.pretty_kripke(module)),
                kind: SymbolKind::CONSTANT,
                tags: None,
                deprecated: None,
                range,
                selection_range: range,
                children: None,
            });
        }
        for c in &module.claims {
            let range = span_to_lsp_range(&state.text, c.span);
            #[allow(deprecated)]
            syms.push(DocumentSymbol {
                name: format!("دعوى: {}", c.arabic_label),
                detail: Some(c.formula.pretty_kripke(module)),
                kind: SymbolKind::FUNCTION,
                tags: None,
                deprecated: None,
                range,
                selection_range: range,
                children: None,
            });
        }

        Ok(Some(DocumentSymbolResponse::Nested(syms)))
    }
}

pub async fn run_lsp_stdio() {
    let stdin = tokio::io::stdin();
    let stdout = tokio::io::stdout();
    let (service, socket) = LspService::new(RaziLspBackend::new);
    Server::new(stdin, stdout, socket).serve(service).await;
}

fn extract_error_span_and_msg(err: &SyntaxError) -> (Span, String) {
    match err {
        SyntaxError::Parse { message, span, .. } => (
            Span::new(span.offset(), span.offset() + span.len()),
            message.clone(),
        ),
        SyntaxError::UnclosedBracket { span, .. } => (
            Span::new(span.offset(), span.offset() + span.len()),
            format!("{err}"),
        ),
        SyntaxError::UnclosedQuote { span, .. } => (
            Span::new(span.offset(), span.offset() + span.len()),
            format!("{err}"),
        ),
    }
}

fn span_to_lsp_range(text: &str, span: Span) -> Range {
    Range::new(
        byte_offset_to_lsp_pos(text, span.start),
        byte_offset_to_lsp_pos(text, span.end),
    )
}

fn byte_offset_to_lsp_pos(text: &str, byte_offset: usize) -> Position {
    let clamped = byte_offset.min(text.len());
    let mut line = 0u32;
    let mut col_utf16 = 0u32;
    for (idx, ch) in text.char_indices() {
        if idx >= clamped {
            break;
        }
        if ch == '\n' {
            line += 1;
            col_utf16 = 0;
        } else {
            col_utf16 += ch.len_utf16() as u32;
        }
    }
    Position::new(line, col_utf16)
}

fn lsp_pos_to_byte_offset(text: &str, pos: Position) -> usize {
    let mut cur_line = 0u32;
    let mut cur_col = 0u32;
    for (idx, ch) in text.char_indices() {
        if cur_line == pos.line && cur_col >= pos.character {
            return idx;
        }
        if ch == '\n' {
            if cur_line == pos.line {
                return idx;
            }
            cur_line += 1;
            cur_col = 0;
        } else {
            cur_col += ch.len_utf16() as u32;
        }
    }
    text.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn utf16_position_roundtrip_arabic() {
        let s = "مقدمة [أ]:\nكل [موجود] [حادث].";
        let pos = byte_offset_to_lsp_pos(s, s.find("كل").unwrap());
        assert_eq!(pos.line, 1);
        assert_eq!(pos.character, 0);
        let back = lsp_pos_to_byte_offset(s, pos);
        assert_eq!(back, s.find("كل").unwrap());
    }
}
