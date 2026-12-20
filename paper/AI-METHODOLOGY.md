# AI involvement and verification

**Binary Digit Changes of the Lemniscate Period**

Mick Darling, Dollhouse Research · 20 December 2026

The manuscript text is primarily AI-generated. Mick Darling directed the research and specified the mathematical target. The proof revision is `e4fb9b2f0f17033fc0701c3a1e32d17ac6656ed2`. The Lean development is unchanged.

## Roles and limits

- DollhouseMCP's Jarvis ensemble (`jarvis-ensemble`), running on Google Antigravity (`Gemini Neon`), coordinated work across platforms and model families.
- OpenAI Codex contributed to proof development, manuscript drafting, source comparison, literature checks and local packaging. The drafting environment reported Codex CLI `0.179.0-alpha.5.1` with configured model label `gpt-6.3-astra` and reasoning effort `high`. These are drafting-session data. They do not identify the model behind every earlier run.
- Anthropic Claude (Fable) conducted an independent read-only review of the Milestone 3 pull request at `8d0e51c5bc3fe5d7196c0ac3225ee429ac53659b`. It rederived the constants and checked the indexing, run endpoints, sorted ranks and threshold. It reported no blocking findings. Fable did not run Lean, inspect the vendored integral definition, or verify hosted jobs.
- Anthropic Claude Fable (`claude-fable-5-2`) independently conducted the Round 1 HumanLean publication fidelity audit of PR #7 at `6ed4fdc7c5a139d74202b118084f9cfbe9001b76`. It compared the manuscript with the Lean declarations and flagged the archive wording, printed links and submission disclosures. It did not rerun Lean or Nanoda. The Dollhouse `math-publication-ensemble` supplied `paper-to-lean-adversarial-referee`, `lean4-claim-to-declaration-mapping`, `lean4-proof-narrative-and-scope-audit` and `hexagon-ai-disclosure-and-metadata`.
- OpenAI Dot (Puck) independently verified the hosted external replay records for the pull request and merged proof, according to the project verification record. The drafting pass also compared both job logs directly.

For earlier sessions across Google Antigravity (Gemini Neon), Puck, Codex and Claude, exact sub-build identifiers were not individually recorded. The Fable model ID above applies specifically to the Round 1 publication audit.

DollhouseMCP portable modular ensembles supported the review. The drafting environment reported server version `2.1.3`.

| Component | Review focus |
| --- | --- |
| `diophantine-transcendence-referee` | Written denominators, ratio gaps, comparison of the same selected determinant |
| `lean4-formalization-auditor` | Natural subtraction, left endpoints, integer logarithms, order of quantifiers |
| `lean4-statement-and-axiom-audit` | Theorem types, exact axiom sets and exported endpoints |
| `research-claims-fact-checker` | Comparison with prior work, revision dates and limits on claims |

See [Mathematical Tooling & Formal Verification](https://dollhouseresearch.com/research/mathematical-tooling/).

## Mathematical evidence

The formal results rest on the Lean 4.34.1 kernel with unmodified upstream Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and the standard axioms `[propext, Classical.choice, Quot.sound]`. Nanoda 0.4.33 independently replayed the declarations exported by lean4export 3.1.0. The proof uses the frozen cubic distribution and earlier Dollhouse Research work identified in the manuscript. The review and timestamp records provide provenance. Neither automated review nor timestamps certify mathematical correctness. The kernels do not check the historical discussion, authorship or fidelity of the prose translation. No claim of line-by-line human verification is made.

The companion files `REPRODUCIBILITY.md` and `AXIOM-AND-REPLAY-RECEIPTS.txt` give the commands, tool revisions and results. The manuscript and verification package have been prepared for public release and submission to Hexagon.
