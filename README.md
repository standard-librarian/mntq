# `razi-lean`

A Rust compiler for post-classical Arabic logic (`.mntq`), backed by `Z3`/`cvc5` over SMT-LIB2, a Lean 4 verification kernel, and an LSP server for *'Ilm al-Kalam*.

- **Stack:** Rust (Edition 2024 Cargo workspace), Lean 4 (`Mathlib`, zero-warning `module` system), and `Z3` / `cvc5` via SMT-LIB2 stdio (`--solver z3` / `--solver cvc5`). No Python.
- **Bimodal Kripke Semantics:** Supports explicit alethic frames (`إطار: K | T | K4 | S4 | S5`) and a separate temporal accessibility relation (`temp`) for Avicennan *Da'ima* (`دائماً`), with kernel-verified separation proofs (`دائماً ⊬ بالضرورة`, `K ⊬ T`).
- **Lean 4 Automation (`Razi.Tactic`):** Built-in `razi_saturate` and `razi_close_exists` tactics for multi-step existential Skolem chains and relational *Qiyas al-Musawah* (transitivity) proofs.
- **Arabic Syntax:** Arguments are written in classical *al-Shamsiyya* / Fakhr al-Din al-Razi Arabic phrasing (`.mntq`), anchored in verbatim classical *matns*, without Western quantifier/function notation (`∀ x y w`, `P(x)`).
- **Arabic Guide:** See [README_AR.md](README_AR.md).

---

## Epistemic Charter (Enforced in Code & CI)

1. **Formal Validity ≠ Truth of Premises:** `razi-lean` verifies *logical validity*, *premise consistency*, *circularity (dawr)*, *redundancy / begging-the-question (musadara)*, and *finite Kripke countermodels (sanad al-man')*. It **never** claims Lean 4 proves metaphysical or theological premises unconditionally.
2. **Kernel Axioms vs. Philosophical Premises:** No theorem is labeled `"0 axioms"` or `"unconditional"` when it depends on explicit *Kalam* hypotheses. Every exported module generates a **Premises Used (`المقدمات المستعملة`)** audit table ([lean/PREMISES_AUDIT.md](lean/PREMISES_AUDIT.md)) separating Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) from explicit *Kalam* premise hypotheses and verbatim `النص الأصلي` quotes.
3. **Mandatory Consistency Gate (`فحص الاتساق`):** Every *Matn / Sharh / Hashiya* premise bundle must pass an automated finite consistency check (`|World| ∈ 1..3`, `|Entity| ∈ 1..6`) and emit a kernel-verified Lean 4 consistency model theorem (`premises_consistent`) proving the premises are non-vacuous and non-contradictory.
4. **Mandatory Countermodel Gate (`سند المنع`):** Every contested *hashiya* premise is paired with an automated finite countermodel synthesized by `Z3` / `cvc5` and verified in Lean 4 proving what breaks when that premise is withheld.
5. **Zero `sorry`, Zero Custom Global `axiom`s:** `razi verify-all` checks all `.mntq` benchmarks, exports compiling Lean 4 modules, runs `cd lean && lake build`, and audits `#print axioms`, failing on any `sorry` or custom axiom.

---

## Architecture

```text
razi-lean/
├── Cargo.toml                 # Workspace root (Rust Edition 2024, no Python)
├── crates/
│   ├── razi-syntax/           # .mntq Arabic lexer, parser, span-preserving AST, Arabic miette diagnostics
│   ├── razi-ir/               # Kripke Modal FOL IR + static Dawr (cycle) DAG analyzer
│   ├── razi-smt/              # SMT-LIB2 emitter + Z3/cvc5 stdio runner + Arabic model narrator + Alloy JSON
│   ├── razi-lean/             # Deterministic .mntq + Z3 models -> Lean 4 transpiler + #print axioms auditor
│   ├── razi-lsp/              # tower-lsp Language Server for .mntq (diagnostics, Dawr warnings, hover)
│   └── razi-cli/              # Single `razi` CLI binary + `razi verify-all` CI gate
├── lean/
│   ├── lakefile.toml
│   ├── lean-toolchain
│   ├── PREMISES_AUDIT.md      # Auto-generated verbatim النص الأصلي + Premises Used tables
│   └── Razi/
│       ├── Core.lean          # Verified bimodal Shamsiyya/Razi Kripke & syllogistic kernel (0 sorry)
│       ├── Tactic.lean        # Lean 4 TacticM multi-round Skolem + Qiyas al-Musawah engine
│       └── Texts/             # Generated compiling Matn/Sharh/Hashiya + Consistency & Countermodels
└── texts/
    ├── sanusi_umm_al_barahin/ # Imam al-Sanusi's verbatim Umm al-Barahin + Sharh + Hashiyat al-Dasuqi/al-Bajuri
    ├── razi_matalib/          # Fakhr al-Din al-Razi (al-Matalib al-'Aliya) & al-Katibi (al-Shamsiyya)
    ├── kalam_non_deception/   # al-Iji (al-Mawaqif) & al-Taftazani: Eternal Kalam & Istihalat al-Kadhib
    ├── falsafa_ibn_sina/      # Ibn Sina (al-Shifa' / al-Isharat) & Imam al-Ghazali (Tahafut al-Falasifa)
    └── ghazali_iqtisad/       # Imam al-Ghazali (al-Iqtisad fi al-I'tiqad Qutb 1): raw gaps & minimal repairs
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

# Cross-verify any command with cvc5
cargo run --bin razi -- --solver cvc5 man texts/sanusi_umm_al_barahin/hashiya.mntq --premise "تعدد الواجب يقتضي إمكان التمانع" --claim "الوحدانية"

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

# Start the .mntq Language Server (LSP) on stdio for VS Code / Zed
cargo run --bin razi -- lsp
```

---

## Classical *Kalam*, *Mantiq*, & *Falsafa* Benchmarks Included

1. ***Umm al-Barahin* (Imam al-Sanusi) + *Sharh* + *Hashiyat al-Dasuqi / al-Bajuri*** (`texts/sanusi_umm_al_barahin/`):
   - Verbatim *matn* proofs (*Ahkam 'Aqliyya*, *Huduth al-A'rad* → *Mulazim al-Hadith Hadith* → *Muhdith*, *Qidam*, *Mukhalafa*, *Qiyam bi-Nafsihi*, *Wahdaniyya*, *Sifat al-Ma'ani*, *Sidq al-Rusul*) plus 4 real *hashiya* objections (`منع`) with `Z3`/`cvc5`-discovered countermodels (including a 2-entity *Dawr* cycle and a 2-deity *Tawafuq* model) and 4 `تقييد` repairs verified in Lean 4.
2. ***al-Matalib al-'Aliya* (Fakhr al-Din al-Razi) & *al-Risala al-Shamsiyya* (al-Katibi)** (`texts/razi_matalib/`):
   - `totality_of_contingents.mntq`: *Majmu' al-Mumkinat* + `منع` on the Hume-Edwards composition premise.
   - `cosmic_dimension_mukhassis.mntq`: *Ikhtisas al-'Alam bi-Hayyiz* & *al-Fa'il al-Mukhtar vs. al-'Illa al-Mujiba*.
   - `bare_identity_vs_tarjih.mntq`: Bare Identity (`A = A`) vs. *Tarjih bila Murajjih* (`نقض` auto-discovers 2-world brute-contingent countermodel).
   - `qiyas_al_musawah_chain.mntq`: Al-Katibi's *Qiyas al-Musawah* & necessity of the *muqaddima ghariba* (transitivity).
   - `shamsiyya_daima_vs_daruriyya.mntq`: Al-Katibi's *Daruriyya* vs. *Da'ima* in bimodal frame `S4` (`□P ⊢ دائماً P`, `دائماً P ⊬ □P`).
3. **Eternal *Kalam* & *Istihalat al-Kadhib* (al-Iji *al-Mawaqif* / al-Taftazani)** (`texts/kalam_non_deception/`):
   - `istihalat_al_kadhib.mntq`: dropping `شمول الكلام للعلم` synthesizes a **2-world lie-relation countermodel** under Necessity, Omniscience, and Non-Contradiction (zero *husn wa qubh 'aqli*).
   - `musadara_trap.mntq`: `فحص المصادرة` catches a disguised single-premise conclusion restatement (`تحذير مصادرة`).
4. ***Falsafa* (Ibn Sina: *al-Shifa'* & *al-Isharat*) vs. *Tahafut al-Falasifa* (Imam al-Ghazali)** (`texts/falsafa_ibn_sina/`):
   - `matn.mntq` & `tahafut_critique.mntq`: accepts the Avicennan *matn* premises and applies Ghazali's *Tahafut* Mas'alas 1, 3, and 13 (`منع` + `فحص المصادرة`).
5. ***al-Iqtisad fi al-I'tiqad* (Imam al-Ghazali, Qutb 1, Da'was 1-4)** (`texts/ghazali_iqtisad/`):
   - `raw_gaps.mntq`: literal encoding of Ghazali's stated premises without *sharh* bridges; `نقض` automatically exposes 4 skipped steps (self-causation, intermediary cause, 2-world modal persistence gap in Da'wa 3, and its 2-world cascade onto Da'wa 4).
   - `sharh_repairs.mntq`: adds only the minimal suppressed premises (`لا انعكاس السببية` and `ما ثبت قدمه استحال عدمه`) and proves their necessity via `منع` in Z3 and Lean 4.

---

## Verbatim *Matn* Examples (RTL `.mntq`)

### 1. Imam al-Sanusi: *Umm al-Barahin* ([texts/sanusi_umm_al_barahin/matn.mntq](texts/sanusi_umm_al_barahin/matn.mntq))

<div dir="rtl" align="right">
<table><tbody><tr><td dir="rtl" align="right">
<code dir="rtl">&#8207;كتاب: أم البراهين (العقيدة الصغرى)</code><br>
<code dir="rtl">&#8207;المصنف: الإمام أبو عبد الله محمد بن يوسف السنوسي التلمساني (ت ٨٩٥ هـ)</code><br>
<code dir="rtl">&#8207;متن: أم البراهين (النص الحرفي الأصلي)</code><br>
<code dir="rtl">&#8207;النص الأصلي: «اعلم أن الحكم العقلي ينحصر في ثلاثة أقسام: الوجوب، والاستحالة، والجواز؛ فالواجب: ما لا يتصور في العقل عدمه، والمستحيل: ما لا يتصور في العقل وجوده، والجائز: ما يصح في العقل وجوده وعدمه. [متن أم البراهين: المقدمة]»</code><br>
<code dir="rtl">&#8207;النص الأصلي: «أما برهان وجوده تعالى فحدوث العالم؛ لأنه لو لم يكن له محدث بل حدث بنفسه لزم أن يكون أحد الأمرين المتساويين مساوياً لصاحبه راجحاً عليه بلا سبب وهو محال. ودليل حدوث العالم ملازمته للأعراض الحادثة من حركة أو سكون أو غيرهما، وملازم الحادث حادث. ودليل حدوث الأعراض مشاهدة تغيرها من عدم إلى وجود ومن وجود إلى عدم. [متن أم البراهين: برهان الوجود]»</code><br>
<code dir="rtl">&#8207;النص الأصلي: «وأما برهان وجوب القدم له تعالى: فلأنه لو لم يكن قديماً لكان حادثاً، فيفتقر إلى محدث، فيلزم الدور أو التسلسل. [متن أم البراهين: برهان القدم]»</code><br>
<code dir="rtl">&#8207;النص الأصلي: «وأما برهان وجوب مخالفته تعالى للحوادث: فلأنه لو ماثل شيئاً منها لكان حادثاً مثلها، وذلك محال لما عرفت قبل من وجوب قدمه تعالى وبقائه. [متن أم البراهين: برهان المخالفة للحوادث]»</code><br>
<code dir="rtl">&#8207;النص الأصلي: «وأما برهان وجوب قيامه تعالى بنفسه: فلأنه تعالى لو احتاج إلى محل لكان صفةً، والصفة لا تتصف بصفات المعاني ولا المعنوية، ومولانا جل وعز يجب اتصافه بهما فليس بصفة. ولو احتاج إلى مخصّص لكان حادثاً، كيف! وقد قام البرهان على وجوب قدمه تعالى وبقائه. [متن أم البراهين: برهان القيام بالنفس]»</code><br>
<code dir="rtl">&#8207;النص الأصلي: «وأما برهان وجوب الوحدانية له تعالى: فلأنه لو لم يكن واحداً لزم أن لا يوجد شيء من العالم للزوم عجزه حينئذ. [متن أم البراهين: برهان الوحدانية]»</code><br>
<code dir="rtl">&#8207;النص الأصلي: «أما برهان وجوب صدقهم عليهم الصلاة والسلام: فلأنهم لو لم يصدقوا للزم الكذب في خبره تعالى، لتصديقه تعالى لهم بالمعجزة النازلة منزلة قوله تعالى: صدق عبدي في كل ما يبلغ عني. [متن أم البراهين: برهان صدق الرسل]»</code><br>
<br>
<code dir="rtl">&#8207;// ١. الأحكام العقلية وبرهان وجوده تعالى (برهان الحدوث الحرفي عند السنوسي)</code><br>
<code dir="rtl">&#8207;مسألة [الأحكام العقلية وبرهان الوجود والحدوث]:</code><br>
<code dir="rtl">&#8207;ذات: [العالم] من [موجود].</code><br>
<code dir="rtl">&#8207;ذات: [الحركة والسكون] من [عرض].</code><br>
<code dir="rtl">&#8207;ذات: [الرسول] من [موجود].</code><br>
<br>
<code dir="rtl">&#8207;مقدمة [حصر القسمة العقلية]: تقسيم (منفصلة حقيقية): كل [موجود] إما [واجب الوجود] وإما [ممكن الوجود].</code><br>
<code dir="rtl">&#8207;مقدمة [انتفاء المستحيل]: لا يوجد [مستحيل الوجود] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [تغير الأعراض المشاهد]: [الحركة والسكون] [متغير من عدم إلى وجود] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [المتغير حادث]: كلما كان الشيء [متغير من عدم إلى وجود] كان [حادث] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [ملازمة العالم للأعراض]: [العالم] [ملازم لـ] [الحركة والسكون] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [ملازم الحادث حادث]: كلما كان الشيء ([ملازم لـ] بعض [حادث]) كان [حادث] بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;دعوى [حدوث العالم]: [العالم] [حادث] بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;مقدمة [افتقار الحادث إلى محدث]: كل [حادث] [مفتقر إلى] بعض [محدث] مغاير له بالضرورة.</code><br>
<code dir="rtl">&#8207;قاعدة علاقة [لا انعكاس الافتقار] (لا انعكاس): [مفتقر إلى].</code><br>
<br>
<code dir="rtl">&#8207;دعوى [إثبات المحدث]: يوجد [محدث] بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;// ٢. برهان وجوب القدم له تعالى</code><br>
<code dir="rtl">&#8207;مسألة [برهان وجوب القدم]:</code><br>
<code dir="rtl">&#8207;مقدمة [قسمة القديم والحادث]: تقسيم (منفصلة حقيقية): كل [محدث] إما [قديم] وإما [حادث].</code><br>
<code dir="rtl">&#8207;مقدمة [امتناع الدور والتسلسل]: كل [محدث] ليس [حادث] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [القديم المحدث واجب الوجود]: كلما كان الشيء ([محدث] و[قديم]) كان [واجب الوجود] بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;دعوى [قدم المحدث ووجوبه]: يوجد [واجب الوجود] بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;// ٣. برهان وجوب مخالفته تعالى للحوادث وبرهان قيامه بنفسه</code><br>
<code dir="rtl">&#8207;مسألة [برهان المخالفة للحوادث والقيام بالنفس]:</code><br>
<code dir="rtl">&#8207;مقدمة [مماثلة الحادث توجب الحدوث]: كلما كان الشيء [مماثل للحوادث] كان [حادث] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [تباين الواجب والحادث]: لا شيء من [واجب الوجود] [حادث] بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;دعوى [مخالفة الواجب للحوادث]: لا شيء من [واجب الوجود] [مماثل للحوادث] بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;مقدمة [المحتاج إلى محل صفة]: كلما كان الشيء [محتاج إلى محل] كان [صفة] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [الصفة لا تتصف بصفات المعاني]: لا شيء من [صفة] [متصف بصفات المعاني] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [اتصاف الواجب بصفات المعاني]: كل [واجب الوجود] [متصف بصفات المعاني] بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;دعوى [قيام الواجب بنفسه]: لا شيء من [واجب الوجود] [محتاج إلى محل] بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;// ٤. برهان وجوب الوحدانية له تعالى (التمانع)</code><br>
<code dir="rtl">&#8207;مسألة [برهان وجوب الوحدانية]:</code><br>
<code dir="rtl">&#8207;مقدمة [وجود العالم المشاهد]: [العالم] [موجود بالفعل] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [تعدد الواجب يقتضي إمكان التمانع]: إذا (ليس (ينحصر [واجب الوجود] في واحد بالضرورة)) لزم (يوجد [تمانع الإرادتين] بالإمكان العام) بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [التمانع يوجب العجز وعدم العالم]: إذا (يوجد [تمانع الإرادتين] بالإمكان العام) لزم (لا يوجد [موجود بالفعل] بالضرورة) بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;دعوى [الوحدانية]: ينحصر [واجب الوجود] في واحد بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;// ٥. برهان وجوب الصدق للرسل</code><br>
<code dir="rtl">&#8207;مسألة [برهان صدق الرسل]:</code><br>
<code dir="rtl">&#8207;مقدمة [تأييد الرسول بالمعجزة]: [الرسول] [مؤيد بالمعجزة] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [المعجزة تصديق إلهي]: كلما كان الشيء [مؤيد بالمعجزة] كان [مصدق بخبر الواجب] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [استحالة الكذب في خبره تعالى]: كل [مصدق بخبر الواجب] [صادق في التبليغ] بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;دعوى [صدق الرسول]: [الرسول] [صادق في التبليغ] بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;فحص الاتساق.</code><br>
<code dir="rtl">&#8207;تحقيق [حدوث العالم].</code><br>
<code dir="rtl">&#8207;تحقيق [إثبات المحدث].</code><br>
<code dir="rtl">&#8207;تحقيق [قدم المحدث ووجوبه].</code><br>
<code dir="rtl">&#8207;تحقيق [مخالفة الواجب للحوادث].</code><br>
<code dir="rtl">&#8207;تحقيق [قيام الواجب بنفسه].</code><br>
<code dir="rtl">&#8207;تحقيق [الوحدانية].</code><br>
<code dir="rtl">&#8207;تحقيق [صدق الرسول].</code>
</td></tr></tbody></table>
</div>

---

### 2. Fakhr al-Din al-Razi (*al-Matalib al-'Aliya*) & al-Katibi (*al-Risala al-Shamsiyya*) (`texts/razi_matalib/`)

#### 2.1 Totality of Contingents & Hume-Edwards Gap ([totality_of_contingents.mntq](texts/razi_matalib/totality_of_contingents.mntq))

<div dir="rtl" align="right">
<table><tbody><tr><td dir="rtl" align="right">
<code dir="rtl">&#8207;كتاب: المطالب العالية من العلم الإلهي (الجزء الأول: إثبات الواجب وإبطال التسلسل)</code><br>
<code dir="rtl">&#8207;المصنف: الإمام فخر الدين محمد بن عمر الرازي (ت ٦٠٦ هـ)</code><br>
<code dir="rtl">&#8207;متن: برهان إمكان جملة الممكنات والمنع على مبدأ التركيب</code><br>
<code dir="rtl">&#8207;النص الأصلي: «لو تسلسلت الأسباب والمسببات إلى غير النهاية، لكانت تلك الجملة (من حيث إنها جملة) ممكنة، ولكان كل واحد من آحاد تلك الجملة أيضاً ممكناً... فلهذه الجملة سبب مغاير لها من حيث إنها تلك الجملة، ومغاير لكل واحد من آحاد تلك الجملة، وكل ما كان مغايراً لجملة الممكنات... فهو ليس بممكن، وكل موجود ليس ممكناً، فهو واجب لذاته. [المطالب العالية من العلم الإلهي: الإمام فخر الدين الرازي، ج١]»</code><br>
<br>
<code dir="rtl">&#8207;مسألة [برهان جملة الممكنات وكشف ثغرة مبدأ التركيب]:</code><br>
<code dir="rtl">&#8207;ذات: [جملة الممكنات] من [موجود].</code><br>
<code dir="rtl">&#8207;ذات: [آحاد الجملة] من [موجود].</code><br>
<br>
<code dir="rtl">&#8207;مقدمة [حصر القسمة]: تقسيم (منفصلة حقيقية): كل [موجود] إما [واجب الوجود] وإما [ممكن الوجود].</code><br>
<code dir="rtl">&#8207;مقدمة [إمكان الآحاد]: [آحاد الجملة] [ممكن الوجود] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [تركب الجملة من ممكنات]: [جملة الممكنات] [مركب من ممكنات] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [مبدأ التركيب]: كلما كان الشيء [مركب من ممكنات] كان [ممكن الوجود] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [افتقار الجملة لسبب مغاير]: كلما كان الشيء ([ممكن الوجود] و[مركب من ممكنات]) كان [محتاج إلى] بعض [مغاير لجملة الممكنات] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [المغاير للجملة ليس ممكنا]: كل [مغاير لجملة الممكنات] [واجب الوجود] بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;دعوى [وجود سبب واجب مغاير للجملة]: يوجد [مغاير لجملة الممكنات] بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;فحص الاتساق.</code><br>
<code dir="rtl">&#8207;تحقيق [وجود سبب واجب مغاير للجملة].</code><br>
<code dir="rtl">&#8207;فحص المصادرة على [وجود سبب واجب مغاير للجملة].</code><br>
<code dir="rtl">&#8207;منع [مبدأ التركيب] عن [وجود سبب واجب مغاير للجملة].</code><br>
<code dir="rtl">&#8207;تقييد [مبدأ التركيب] عن [وجود سبب واجب مغاير للجملة] بـ: كل [مركب من ممكنات] [ممكن الوجود] بالضرورة.</code>
</td></tr></tbody></table>
</div>

#### 2.2 Cosmic Specification → Free Specifier (*Mukhassis*) ([cosmic_dimension_mukhassis.mntq](texts/razi_matalib/cosmic_dimension_mukhassis.mntq))

<div dir="rtl" align="right">
<table><tbody><tr><td dir="rtl" align="right">
<code dir="rtl">&#8207;كتاب: المطالب العالية من العلم الإلهي (ج١ وج٤: دليل التخصيص بالحيز والمقدار والفرق بين الفاعل المختار والعلة الموجبة)</code><br>
<code dir="rtl">&#8207;المصنف: الإمام فخر الدين محمد بن عمر الرازي (ت ٦٠٦ هـ)</code><br>
<code dir="rtl">&#8207;متن: اختصاص كرة العالم بحيز معين وإثبات الفاعل المختار</code><br>
<code dir="rtl">&#8207;النص الأصلي: «الثاني عشر: ثبت بالدليل وجود خلاء لا نهاية له، خارج العالم، فوقوع كرة العالم في الجزء المعين من ذلك الخلاء، دون سائر الأجزاء من الجائزات... لو كانت الحركتان متساويتين بالنسبة إلى ذلك الفلك المعين، لكان اختصاصه بتلك الحركة المعينة دون سائر الحركات رجحاناً لأحد طرفي الممكن لا لمرجح، وهو محال. [المطالب العالية: فخر الدين الرازي، ج١]»</code><br>
<code dir="rtl">&#8207;النص الأصلي: «واعلم أن المؤثر على قسمين: أحدهما: الفاعل المختار. والثاني: العلة الموجبة. إذا ثبت هذا فنقول: إن الفلاسفة والمتكلمين اتفقوا على أن إسناد الأثر القديم إلى الفاعل المختار محال، واتفقوا على أن إسناد الأثر القديم إلى العلة القديمة غير ممتنع. [المطالب العالية: فخر الدين الرازي، ج٤]»</code><br>
<br>
<code dir="rtl">&#8207;مسألة [تخصيص حيز العالم ومقداره بالمخصّص المختار]:</code><br>
<code dir="rtl">&#8207;ذات: [اختصاص كرة العالم].</code><br>
<br>
<code dir="rtl">&#8207;مقدمة [جواز الاختصاص بالإمكان الخاص]: [اختصاص كرة العالم] [ممكن التفاوت] بالإمكان الخاص.</code><br>
<code dir="rtl">&#8207;مقدمة [وقوع الاختصاص بالفعل]: [اختصاص كرة العالم] [متحقق بجزء معين] بالفعل.</code><br>
<code dir="rtl">&#8207;مقدمة [افتقار الاختصاص إلى مؤثر]: كلما كان الشيء [متحقق بجزء معين] كان [له مؤثر مخصّص] بالفعل.</code><br>
<code dir="rtl">&#8207;مقدمة [حصر المؤثر في قسمين]: تقسيم (منفصلة حقيقية): كل [له مؤثر مخصّص] إما [معلول لعلة موجبة] وإما [مخصّص بفاعل مختار].</code><br>
<code dir="rtl">&#8207;مقدمة [بطلان العلة الموجبة]: لا شيء من [ممكن التفاوت] [معلول لعلة موجبة] بالفعل.</code><br>
<code dir="rtl">&#8207;مقدمة [معلومية جواز التفاوت بالفعل]: [اختصاص كرة العالم] [ممكن التفاوت] بالفعل.</code><br>
<code dir="rtl">&#8207;مقدمة [ثبوت الفاعل المختار]: كلما كان الشيء [مخصّص بفاعل مختار] كان [دال على فاعل مختار] بالفعل.</code><br>
<br>
<code dir="rtl">&#8207;دعوى [إثبات المخصّص المختار]: يوجد [دال على فاعل مختار] بالفعل.</code><br>
<br>
<code dir="rtl">&#8207;فحص الاتساق.</code><br>
<code dir="rtl">&#8207;تحقيق [إثبات المخصّص المختار].</code><br>
<code dir="rtl">&#8207;فحص المصادرة على [إثبات المخصّص المختار].</code><br>
<code dir="rtl">&#8207;منع [بطلان العلة الموجبة] عن [إثبات المخصّص المختار].</code><br>
<code dir="rtl">&#8207;تقييد [بطلان العلة الموجبة] عن [إثبات المخصّص المختار] بـ: كلما كان الشيء ([ممكن التفاوت] و[متحقق بجزء معين]) كان ليس [معلول لعلة موجبة] بالفعل.</code>
</td></tr></tbody></table>
</div>

#### 2.3 Bare Identity (`A = A`) vs. *Tarjih bila Murajjih* ([bare_identity_vs_tarjih.mntq](texts/razi_matalib/bare_identity_vs_tarjih.mntq))

<div dir="rtl" align="right">
<table><tbody><tr><td dir="rtl" align="right">
<code dir="rtl">&#8207;كتاب: المطالب العالية من العلم الإلهي (ج١: إبطال الترجيح بلا مرجّح)</code><br>
<code dir="rtl">&#8207;المصنف: الإمام فخر الدين محمد بن عمر الرازي (ت ٦٠٦ هـ)</code><br>
<code dir="rtl">&#8207;متن: الهوية المجردة (أ = أ) مقابل مبدأ امتناع الترجيح بلا مرجّح</code><br>
<code dir="rtl">&#8207;النص الأصلي: «أما القسم الأول: وهو أن يقال: استوى الطرفان واعتدل الجانبان من غير رجحان: فهذا باطل لوجوه: الأول: إنه يقتضي رجحان أحد طرفي الممكن على الآخر، لا لمرجح وإن جاز ذلك، فلم لا يجوز رجحان وجود العالم على عدمه لا لمرجح؟ والثاني: وهو أن الإيجاد ترجيح لجانب الوجود، وحصول الترجيح حال حصول الاستواء: محال. [المطالب العالية من العلم الإلهي: فخر الدين الرازي، ج١]»</code><br>
<br>
<code dir="rtl">&#8207;مسألة [اختبار الكفاية المنطقية للهوية المجردة بدون مبدأ الترجيح]:</code><br>
<code dir="rtl">&#8207;ذات: [العالم].</code><br>
<br>
<code dir="rtl">&#8207;مقدمة [قانون الهوية]: [العالم] مطابق لـ [العالم] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [عدم التناقض]: لا شيء من [موجود] ([موجود] وليس [موجود]) بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [إمكان العالم الخاص]: [العالم] [موجود] بالإمكان الخاص.</code><br>
<code dir="rtl">&#8207;مقدمة [تحقق العالم بالفعل]: [العالم] [موجود] بالفعل.</code><br>
<br>
<code dir="rtl">&#8207;دعوى [وجود مرجح للعالم]: [العالم] [محتاج إلى] بعض [مرجّح] بالفعل.</code><br>
<br>
<code dir="rtl">&#8207;فحص الاتساق.</code><br>
<code dir="rtl">&#8207;نقض [وجود مرجح للعالم].</code>
</td></tr></tbody></table>
</div>

#### 2.4 *Qiyas al-Musawah* & *al-Daruriyya vs. al-Da'ima* ([qiyas_al_musawah_chain.mntq](texts/razi_matalib/qiyas_al_musawah_chain.mntq), [shamsiyya_daima_vs_daruriyya.mntq](texts/razi_matalib/shamsiyya_daima_vs_daruriyya.mntq))

<div dir="rtl" align="right">
<table><tbody><tr><td dir="rtl" align="right">
<code dir="rtl">&#8207;كتاب: الرسالة الشمسية في القواعد المنطقية والمطالب العالية: قياس المساواة</code><br>
<code dir="rtl">&#8207;المصنف: نجم الدين علي بن عمر الكاتبي القزويني (ت ٦٧٥ هـ) والإمام فخر الدين الرازي</code><br>
<code dir="rtl">&#8207;متن: قياس المساواة والمقدمة الغريبة في تعدّي نسبة الاحتياج</code><br>
<code dir="rtl">&#8207;النص الأصلي: «وما يلزم لا لذاته - بل بواسطة مقدمة غريبة - كما في قياس المساواة، وهو ما يتركب من قضيتين متعلق محمول أولاهما يكون موضوع الأخرى، كقولنا: (أ) مساوٍ لـ (ب) و(ب) مساوٍ لـ (ج)، فإنهما يستلزمان أن (أ) مساوٍ لـ (ج)، لكن لا لذاتهما، بل بواسطة مقدمة غريبة، وهي: إن كل مساوٍ للمساوي لشيء مساوٍ له. [الرسالة الشمسية: نجم الدين الكاتبي القزويني، المقالة الثالثة: في القياس]»</code><br>
<br>
<code dir="rtl">&#8207;مسألة [قياس المساواة العلائقي في الاحتياج وكشف ضرورة المقدمة الغريبة]:</code><br>
<code dir="rtl">&#8207;ذات: [العالم].</code><br>
<br>
<code dir="rtl">&#8207;مقدمة [كون العالم معلولا]: [العالم] [معلول أول] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [افتقار المعلول للوسيط]: كل [معلول أول] [محتاج إلى] بعض [سبب متوسط] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [افتقار الوسيط للواجب]: كل [سبب متوسط] [محتاج إلى] بعض [واجب الوجود] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [قياس المساواة في الاحتياج]: قاعدة علاقة (تعدّي): [محتاج إلى].</code><br>
<br>
<code dir="rtl">&#8207;دعوى [انتهاء العالم بالمساواة إلى الواجب]: [العالم] [محتاج إلى] بعض [واجب الوجود] بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;فحص الاتساق.</code><br>
<code dir="rtl">&#8207;تحقيق [انتهاء العالم بالمساواة إلى الواجب].</code><br>
<code dir="rtl">&#8207;فحص المصادرة على [انتهاء العالم بالمساواة إلى الواجب].</code><br>
<code dir="rtl">&#8207;منع [قياس المساواة في الاحتياج] عن [انتهاء العالم بالمساواة إلى الواجب].</code><br>
<code dir="rtl">&#8207;تقييد [قياس المساواة في الاحتياج] عن [انتهاء العالم بالمساواة إلى الواجب] بـ: قاعدة علاقة (تعدّي): [محتاج إلى].</code>
</td></tr></tbody></table>
</div>

<div dir="rtl" align="right">
<table><tbody><tr><td dir="rtl" align="right">
<code dir="rtl">&#8207;كتاب: الرسالة الشمسية في القواعد المنطقية (المقالة الثانية: القضايا الموجهة البسائط)</code><br>
<code dir="rtl">&#8207;المصنف: نجم الدين علي بن عمر الكاتبي القزويني (ت ٦٧٥ هـ) وشرح قطب الدين الرازي (ت ٧٦٦ هـ)</code><br>
<code dir="rtl">&#8207;متن: الضرورية المطلقة والدائمة المطلقة</code><br>
<code dir="rtl">&#8207;إطار: S4</code><br>
<code dir="rtl">&#8207;النص الأصلي: «الأولى: الضرورية المطلقة؛ وهي التي يُحكم فيها بضرورة ثبوت المحمول للموضوع أو سلبه عنه ما دامت ذات الموضوع موجودة، كقولنا: بالضرورة كل إنسان حيوان، وبالضرورة لا شيء من الإنسان بحجر. [الرسالة الشمسية: نجم الدين الكاتبي، المقالة الثانية]»</code><br>
<code dir="rtl">&#8207;النص الأصلي: «الثانية: الدائمة المطلقة؛ وهي التي يحكم فيها بدوام ثبوت المحمول للموضوع أو سلبه عنه ما دامت ذات الموضوع موجودة. مثالها إيجاباً وسلباً ما مرّ. [الرسالة الشمسية: نجم الدين الكاتبي، المقالة الثانية]»</code><br>
<br>
<code dir="rtl">&#8207;مسألة [الفرق بين الضرورية المطلقة والدائمة المطلقة في إطار S4]:</code><br>
<code dir="rtl">&#8207;ذات: [الإنسان] من [موجود].</code><br>
<code dir="rtl">&#8207;ذات: [الفلك] من [موجود].</code><br>
<br>
<code dir="rtl">&#8207;مقدمة [ضرورية إيجابية من المتن]: [الإنسان] [حيوان] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [ضرورية سلبية من المتن]: [الإنسان] ليس [حجر] بالضرورة.</code><br>
<code dir="rtl">&#8207;مقدمة [دائمة مطلقة]: [الفلك] [متحرك] دائماً.</code><br>
<br>
<code dir="rtl">&#8207;دعوى [الضرورة تستلزم الدوام]: [الإنسان] [حيوان] دائماً.</code><br>
<code dir="rtl">&#8207;دعوى [الدوام يستلزم الضرورة]: [الفلك] [متحرك] بالضرورة.</code><br>
<br>
<code dir="rtl">&#8207;فحص الاتساق.</code><br>
<code dir="rtl">&#8207;تحقيق [الضرورة تستلزم الدوام].</code><br>
<code dir="rtl">&#8207;نقض [الدوام يستلزم الضرورة].</code>
</td></tr></tbody></table>
</div>
