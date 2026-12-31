# `razi-lean`

**A 100% Pure-Rust Post-Classical Arabic *Mantiq* (`.mntq`) Compiler, `Z3` *Hashiya* Countermodel Engine, Lean 4 Verification Kernel, LSP, and RTL Scholar Workbench for *'Ilm al-Kalam*.**

- **Zero Python anywhere in the repository** — 100% Pure Rust (Edition 2024 Cargo workspace) + Lean 4 (`Mathlib`, zero-warning `module` system) + **`Z3` and live-verified `cvc5`** via clean SMT-LIB2 stdio (`--solver z3` / `--solver cvc5`).
- **Parameterized Bimodal Kripke Semantics** — Supports explicit alethic frames (`إطار: K | T | K4 | S4 | S5`) AND a distinct temporal/state accessibility relation (`temp`) for Avicennan *Da'ima* (`دائماً`), plus kernel-verified separation proofs (`دائماً ⊬ بالضرورة`, `K ⊬ T`).
- **Multi-Round Skolem & Relational Automation (`Razi.Tactic`)** — Built-in Lean 4 `razi_saturate` + `razi_close_exists` metaprogramming tactic discharging multi-step existential Skolem chains and relational *Qiyas al-Musawah* (transitivity) proofs automatically.
- **Classical Arabic First** — Scholars write authentic *al-Shamsiyya* / Fakhr al-Din al-Razi Arabic logic (`.mntq`) without ever typing Western quantifier/function notation (`∀ x y w`, `P(x)`).
- **Arabic Guide:** See [README_AR.md](README_AR.md) for the classical Arabic handbook (in the style of Fakhr al-Din al-Razi).

---

## Epistemic Charter (Enforced in Code & CI)

1. **Formal Validity ≠ Truth of Premises:** `razi-lean` verifies *logical validity*, *premise consistency*, *circularity (dawr)*, *redundancy / begging-the-question (musadara)*, and *finite Kripke countermodels (sanad al-man')*. It **never** claims Lean 4 proves metaphysical or theological premises unconditionally.
2. **Kernel Axioms vs. Philosophical Premises:** No theorem is labeled `"0 axioms"` or `"unconditional"` when it depends on explicit *Kalam* hypotheses. Every exported module generates a **Premises Used (`المقدمات المستعملة`)** audit table separating Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) from explicit *Kalam* premise hypotheses.
3. **Mandatory Consistency Gate (`فحص الاتساق`):** Every *Matn / Sharh / Hashiya* premise bundle must pass an automated finite consistency check (`|World| ∈ 1..3`, `|Entity| ∈ 1..6`) and emit a kernel-verified Lean 4 consistency model theorem (`premises_consistent`) proving the premises are non-vacuous and non-contradictory.
4. **Mandatory Countermodel Gate (`سند المنع`):** Every contested *hashiya* premise is paired with an automated finite countermodel synthesized by `Z3` and verified in Lean 4 proving what breaks when that premise is withheld.
5. **Zero `sorry`, Zero Custom Global `axiom`s:** `razi verify-all` checks all `.mntq` benchmarks, exports compiling Lean 4 modules, runs `cd lean && lake build`, and audits `#print axioms`, failing on any `sorry` or custom axiom.

---

## Architecture

```text
razi-lean/
├── Cargo.toml                 # Workspace root (100% Pure Rust, Edition 2024, ZERO Python)
├── crates/
│   ├── razi-syntax/           # .mntq Arabic lexer, parser, span-preserving AST, Arabic miette diagnostics
│   ├── razi-ir/               # Kripke Modal FOL IR + static Dawr (cycle) DAG analyzer
│   ├── razi-smt/              # SMT-LIB2 emitter + Z3/cvc5 stdio runner + Arabic model narrator + Alloy JSON
│   ├── razi-lean/             # Deterministic .mntq + Z3 models -> Lean 4 transpiler + #print axioms auditor
│   ├── razi-lsp/              # tower-lsp Language Server for .mntq (diagnostics, Dawr warnings, hover)
│   ├── razi-studio/           # axum + rust-embed RTL Arabic / LTR English Workbench + Alloy-style SVG
│   └── razi-cli/              # Single `razi` CLI binary + `razi verify-all` CI gate
├── lean/
│   ├── lakefile.toml
│   ├── lean-toolchain
│   └── Razi/
│       ├── Core.lean          # Verified Shamsiyya/Razi modal, syllogistic, Khulf, Sabr & Musawah kernel
│       └── Texts/             # Generated compiling Matn/Sharh/Hashiya + Consistency & Countermodels
└── texts/
    ├── sanusi_umm_al_barahin/ # Imam al-Sanusi's Umm al-Barahin + Sharh + Hashiyat al-Dasuqi/al-Bajuri
    ├── razi_matalib/          # Fakhr al-Din al-Razi's al-Matalib al-'Aliya gap-discovery suite
    └── kalam_non_deception/   # Eternal Kalam & Istihalat al-Kadhib (2-world lie countermodel + Musadara trap)
```

---

## CLI Usage (`razi`)

```bash
# Build & run all Rust unit/integration tests
cargo test --workspace

# Full CI gate: verify all texts/ in Z3, export Lean 4, run `lake build` & `#print axioms` audit
cargo run --bin razi -- verify-all

# Verify a single text (Dawr + Consistency + Validity + Musadara + Hashiya directives)
cargo run --bin razi -- check texts/sanusi_umm_al_barahin/hashiya.mntq

# Drop a contested premise and synthesize a classical Arabic countermodel (سند المنع)
cargo run --bin razi -- man texts/kalam_non_deception/istihalat_al_kadhib.mntq --premise "شمول الكلام للعلم"

# Search for a countermodel refuting a claim under current premises (نقض)
cargo run --bin razi -- naqd texts/razi_matalib/bare_identity_vs_tarjih.mntq

# Run the mandatory Consistency Gate alone (فحص الاتساق)
cargo run --bin razi -- itsaq texts/sanusi_umm_al_barahin/matn.mntq

# Extract minimal unsat core & detect begging-the-question (فحص المصادرة)
cargo run --bin razi -- musadara texts/kalam_non_deception/musadara_trap.mntq

# Transpile a .mntq file + Z3 models into a standalone Lean 4 module
cargo run --bin razi -- export-lean texts/razi_matalib/totality_of_contingents.mntq --out /tmp/Totality.lean

# Launch the embedded RTL Arabic / LTR English Scholar Workbench (http://127.0.0.1:7860)
cargo run --bin razi -- studio --port 7860

# Start the .mntq Language Server (LSP) on stdio for VS Code / Zed
cargo run --bin razi -- lsp
```

---

## Classical *Kalam* Benchmarks Included

1. ***Umm al-Barahin* (Imam al-Sanusi) + *Sharh* + *Hashiyat al-Dasuqi / al-Bajuri*** (`texts/sanusi_umm_al_barahin/`):
   - Multi-file `matn.mntq` → `sharh.mntq` → `hashiya.mntq` covering the 3 *Ahkam 'Aqliyya*, *Imkan*, Simplicity (*نفي التركيب*), Omnipotence, Uniqueness (*Burhan al-Tamanu'*), and Prophethood, plus 3 real *hashiya* objections (`منع`) with `Z3`-discovered countermodels and `تقييد` repairs verified in Lean 4.
2. ***al-Matalib al-'Aliya* (Fakhr al-Din al-Razi) Gap-Discovery Suite** (`texts/razi_matalib/`):
   - Totality of Contingents (`totality_of_contingents.mntq`) + `منع` on the Hume–Edwards composition premise.
   - Arbitrary Cosmic Dimension → Free Specifier (`cosmic_dimension_mukhassis.mntq`) + `منع` on blind necessitating cause.
   - Bare Identity (`A = A`) vs. *Tarjih bila Murajjih* (`bare_identity_vs_tarjih.mntq`) where `نقض` automatically synthesizes a 2-world brute-contingent countermodel.
3. **Eternal *Kalam* & *Istihalat al-Kadhib* Stress Test** (`texts/kalam_non_deception/`):
   - Pure Ash'ari *Hasr al-Ta'alluqat* framing (zero *husn wa qubh 'aqli*).
   - `istihalat_al_kadhib.mntq`: dropping `شمول الكلام للعلم` automatically synthesizes a **2-world lie-relation countermodel** where Necessity, Omniscience, and Non-Contradiction all hold while Eternal *Kalam* affirms a falsehood in world 2.
   - `musadara_trap.mntq`: `فحص المصادرة` catches a disguised single-premise conclusion restatement (`تحذير مصادرة`).
