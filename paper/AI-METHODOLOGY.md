# AI involvement and verification

**Binary Digit Changes of the Lemniscate Period**

Mick Darling, Dollhouse Research · 19 December 2026 · Private draft

The manuscript text is primarily AI-generated. Mick Darling directed the research and specified the mathematical target. The proof revision is `e4fb9b2f0f17033fc0701c3a1e32d17ac6656ed2`. This documentation change leaves the Lean development unchanged.

## Roles and limits

- Google Antigravity (Jarvis) coordinated work across platforms and model families.
- OpenAI Codex contributed to proof development, manuscript drafting, source comparison, literature checks and local packaging. The drafting environment reported Codex CLI `0.179.0-alpha.5.1` with configured model label `gpt-6.3-astra` and reasoning effort `high`. These are drafting-session data. They do not identify the model behind every earlier run.
- Anthropic Claude (Fable) conducted an independent read-only review of the Milestone 3 pull request at `8d0e51c5bc3fe5d7196c0ac3225ee429ac53659b`. It rederived the constants and checked the indexing, run endpoints, sorted ranks and threshold. It reported no blocking findings. Fable did not run Lean, inspect the vendored integral definition, or verify hosted jobs.
- OpenAI Dot (Puck) independently verified the hosted external replay records for the pull request and merged proof, according to the project verification record. The drafting pass also compared both job logs directly. No model build identifiers beyond the recorded labels are asserted for these reviewers or the orchestrator.

DollhouseMCP portable modular ensembles supported the review. The drafting environment reported server version `2.1.3`.

| Component | Review focus |
| --- | --- |
| `diophantine-transcendence-referee` | Written denominators, ratio gaps, comparison of the same selected determinant |
| `lean4-formalization-auditor` | Natural subtraction, left endpoints, integer logarithms, order of quantifiers |
| `lean4-statement-and-axiom-audit` | Theorem types, exact axiom sets and exported endpoints |
| `research-claims-fact-checker` | Comparison with prior work, revision dates and limits on claims |

See [Mathematical Tooling & Formal Verification](https://dollhouseresearch.com/research/mathematical-tooling/).

## Mathematical evidence

The formal results rest on the Lean 4.34.1 kernel with unmodified upstream Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`, the standard axioms `[propext, Classical.choice, Quot.sound]` and independent Nanoda replay of the exported closure. The proof uses the frozen cubic distribution and earlier Dollhouse Research work identified in the manuscript. The review and timestamp records provide provenance. Neither automated review nor timestamps certify mathematical correctness. The kernels do not check the historical discussion, authorship or fidelity of the prose translation. No claim of line-by-line human verification is made.

The companion files `REPRODUCIBILITY.md` and `AXIOM-AND-REPLAY-RECEIPTS.txt` give the commands, tool revisions and results. This is a private manuscript package. It has not been submitted for publication.
