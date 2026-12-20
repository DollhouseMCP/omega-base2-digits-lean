# Reproducing Binary Digit Changes of the Lemniscate Period

Mick Darling, Dollhouse Research · 20 December 2026

## Proof snapshot

For the Lean build, use a fresh checkout of the GitHub repository `DollhouseMCP/omega-base2-digits-lean` at the proof commit below. The paper was added later. Build it from the revision containing this guide.

| Component | Version or revision |
| --- | --- |
| Proof | `e4fb9b2f0f17033fc0701c3a1e32d17ac6656ed2` |
| Lean 4.34.1 | `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib, upstream without patches | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Frozen cubic distribution | [arXiv 2610.26539v1, 19 October 2026](https://arxiv.org/abs/2610.26539v1) |
| Cubic source manifest SHA-256 | `de28851d30741dd56cc1bcc39ff3b442d6d5fc06738ee5baa4267553d3816f03` |
| lemniscate-partly-smooth, 9 December 2026 | `812931454528363fd8485e6e27dd76af69b1d962` |
| pi-exchange-complexity, 16 December 2026, exchange source | `32ca4913ccfd96603b6c83b9509111036f181c5b` |
| lean4export 3.1.0 | `076e8e57707e813375e8f9da8bf989799ace9680` |
| Nanoda 0.4.33 | `7aa17cf6d5aca6a298db935f5a317076db2d1e25` |

The fetcher verifies the frozen source and verifier, checks the lemniscate tree against `scripts/lemniscate.sha256` and links its nested dependency to the same cubic tree. This supplies a single OAI source tree. The exchange lemma is included in the project.

## Build and replay

Use Bash, Git, curl, tar, shasum, Python 3.11 or newer, elan and Rust with Cargo. From the proof root on Linux run the following. On macOS prefix each Lake invocation and the external replay script with `taskpolicy -b env LEAN_NUM_THREADS=2`, including the exporter build inside its subshell.

```sh
set -eu
export LEAN_NUM_THREADS=2
bash scripts/fetch_deps.sh
lake exe cache get
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Axioms.lean > .lake/axioms.log
python3 scripts/check_lean_axioms.py .lake/axioms.log
lake env lean -DautoImplicit=false -DwarningAsError=true Controls.lean
bash scripts/guard_proof_sources.sh
lake env leanchecker -v OmegaBase2

git clone https://github.com/leanprover/lean4export.git .lake/lean4export
git -C .lake/lean4export checkout --detach 076e8e57707e813375e8f9da8bf989799ace9680
(cd .lake/lean4export && lake +leanprover/lean4:v4.34.1 build)
git clone https://github.com/ammkrn/nanoda_lib.git .lake/nanoda
git -C .lake/nanoda checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
cargo build --manifest-path .lake/nanoda/Cargo.toml --locked --release -j 2 \
  --target-dir .lake/nanoda/target
bash scripts/check_external_kernel.sh .lake/lean4export .lake/nanoda .lake/audit
```

The external script pins both tools, exports the ordered endpoints of `Axioms.lean` and treats any other axiom as a hard error. Compare the 60 results and the 123,416-declaration replay with `AXIOM-AND-REPLAY-RECEIPTS.txt`. The export hash covers the NDJSON stream. The attested manifest covers a different set of files.

## Verification records

At publication, the public verification receipts are archived with the
public release and Zenodo deposit in the attestation pack. These include the SHA-256
manifest, Ed25519 signature and public key, RFC 3161 responses (.tsr)
and OpenTimestamps proofs (.ots). No private key is included. The original
proof-stage timestamp receipts are also available on request.

The tracked text receipt (AXIOM-AND-REPLAY-RECEIPTS.txt) and the
commit-pinned reproduction procedure (REPRODUCIBILITY.md) are the primary
durable evidence. The GitHub Actions job URLs are secondary pointers.
GitHub retains job logs for 90 days by default.

To check the pack, compare the digest of `manifest.sha256` and the value inside `commitment.txt` with the tracked receipt, then verify the signatures and timestamp proofs. The pack is optional for Lean replay.

## Statement checks

- The integral and integrand are in `vendor/chudnovsky/QuadraticPi/LemniscateTarget.lean` (attested SHA-256 `3c72771d383f81d15e002667998a517a113f8ff555937288376ca9ada00c284c`).
- Read `OmegaBase2/DigitChanges.lean` for the left indices `1 ≤ i < N`, natural logarithms in the rate, and the integer threshold `2^72 ≤ Nat.log 2 N`. The scale at equality is 8.
- `Controls.lean` checks the weak all-ones bound at 3/8 using floor plus one, strictness for zeros at 9/16, sorted one-based ranks 3 and 5 selecting 3 and 8, and failure of the strict gap for consecutive denominator exponents. These examples complement the universal theorems.
- For exact signatures compare the paper table with `Axioms.lean` and the printed types in the log. Neither the explicit count nor tuple exclusion supplies an effective last exceptional denominator.

## Manuscript

Install pdfLaTeX, BibTeX, the plain bibliography style and Poppler (including `pdfinfo` for the build and `pdftoppm` for inspection). Use a full TeX Live installation or install the packages in the preamble and their dependencies. In particular, include NewTX, Inconsolata, microtype, booktabs, fancyhdr, titlesec and `upquote`. Inconsolata loads `upquote.sty` implicitly. On minimal TeX Live installations also check for `xpatch`, `xstring`, `mweights`, `scalefnt.sty` (carlisle) and `centernot.sty` (oberdiek).

The release build reported `pdfTeX 3.141592653-2.6-1.40.29 (TeX Live 2026)` and `BibTeX 0.99e (TeX Live 2026)`. From the documentation checkout root build in a temporary directory.

```sh
set -eu
build=$(mktemp -d)
cp paper/main.tex paper/references.bib "$build/"
(
  cd "$build"
  pdflatex -interaction=nonstopmode -halt-on-error main.tex
  bibtex main
  pdflatex -interaction=nonstopmode -halt-on-error main.tex
  pdflatex -interaction=nonstopmode -halt-on-error main.tex
  pdfinfo main.pdf
)
cp "$build/main.pdf" paper/main.pdf
```

Check the final log and BibTeX transcript for diagnostics, then inspect the pages with Poppler. Only the PDF, TeX, bibliography and three provenance files belong in the manuscript directory.
