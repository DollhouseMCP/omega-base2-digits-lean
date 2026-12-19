# Ratio interpolation for the lemniscate period

Milestone 1 proves that ratio-separated written weights give nonzero full-row
minors of the elliptic interpolation matrix for arbitrarily large cutoffs.
This is a step toward studying binary digit changes of
$\Omega=2\int_0^1(1-x^4)^{-1/2}\,dx$.

The main result is [`QuadraticPi.OmegaBase2.Schedule.cofinal_minors`](OmegaBase2.lean).
Fix $k\ge 8$, $T=2^k$, $m=100kT^2$, $d=32km$ and $D=2^d$.
Take $m$ written pairs with nonzero integer numerators and integer
denominators $q_i\ge2$. Write $w_i=\lceil\log q_i\rceil$.
The hypotheses are $w_1>D$ and $w_{i+1}>D w_i$. For every lower cutoff
$L$ the theorem supplies a positive $H\ge L$, a sufficient truncation $S$
and an injective selection of columns with nonzero determinant.

The divisibility modulus for packet surjectivity is chosen before the
centers. The threshold for sufficiently large multiples can depend on the
tuple. This gives no uniform bound on that threshold or on the last
exceptional denominator.

## Proof map

* [ExchangeLemma](OmegaBase2/ExchangeLemma.lean) proves ordinary and frame
  basis exchange. The frame can change the least-weight direction.
* [RatioCurveInequality](OmegaBase2/RatioCurveInequality.lean) retains the
  original jets $V=(v_0,w_i/\theta)$ for the auxiliary polynomial and
  contacts. It uses $V^*=(w_0,w_i/\theta)$ to charge derivatives and
  establish persistence. Both inflated volume bounds use the original
  weights. The exchange step works on the intrinsic $m+1$ coordinates.
* [RatioParameters](OmegaBase2/RatioParameters.lean) proves the explicit
  schedule, both volume bounds, the intrinsic gaps, and the label, cost
  and collision inequalities. Bernoulli's inequality on blocks of $T^2$
  factors gives $(1+T^{-2})^m\ge T^{100}$. The resulting `scalarData`
  has cost 1000 and exponent parameter $2+128/T$.
* [RatioInterpolation](OmegaBase2/RatioInterpolation.lean) uses the curve
  bound to prove ampleness, eventual packet and matrix surjectivity, and
  nonzero selected minors. Each fixed coordinate separates the Gaussian
  grid because its multiplier is nonzero. Different coordinates may
  represent equal fractions.
* [OmegaBase2](OmegaBase2.lean) combines these results and bounds the
  finite costs at $X=(8m+16)T^2+1$.

## Open boundaries

[Milestone 2](https://github.com/DollhouseMCP/omega-base2-digits-lean/issues/2)
still needs the arithmetic and analytic
contradiction on the same minor for arbitrary written dyadic pairs.
[Milestone 3](https://github.com/DollhouseMCP/omega-base2-digits-lean/issues/3)
still needs the block counting argument and
optimization. No quantitative binary digit-change rate is claimed here.

## Reproduction

Run the following from a fresh checkout with elan, Python 3, Git, curl,
tar and shasum available. On macOS use the background scheduling prefix
`taskpolicy -b env LEAN_NUM_THREADS=2` for each Lake invocation.

```sh
export LEAN_NUM_THREADS=2
bash scripts/fetch_deps.sh
lake exe cache get
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Axioms.lean > .lake/axioms.log
python3 scripts/check_lean_axioms.py .lake/axioms.log
lake env lean -DautoImplicit=false -DwarningAsError=true Controls.lean
bash scripts/guard_proof_sources.sh
lake env leanchecker -v OmegaBase2
```

[Axioms.lean](Axioms.lean) lists the public theorems. The audit requires
exactly `propext`, `Classical.choice` and `Quot.sound` for each.
[Controls.lean](Controls.lean) checks four exact schedules, strict
boundaries and the equal-value dyadic example.
[Ubuntu CI](.github/workflows/lean.yml) builds lean4export at `076e8e57`
and Nanoda at `7aa17cf6`, then replays the dependency closure of the
same endpoints with unpermitted axioms treated as hard errors.

## Dependencies and provenance

* Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
* G. V. Chudnovsky's [frozen cubic distribution](https://arxiv.org/abs/2610.26539v1)
  supplies QuadraticPi and the single OAI source tree. The fetcher checks
  the archive, source manifest and verifier by SHA-256 before running the
  upstream checks. The curve and interpolation proofs adapt its geometric
  arguments to ratio gaps. Its source notices remain in the fetched tree.
* [lemniscate-partly-smooth](https://github.com/DollhouseMCP/lemniscate-partly-smooth/tree/812931454528363fd8485e6e27dd76af69b1d962)
  supplies the determinant interfaces, scalar estimates and verification
  tooling adapted here. The [manifest](scripts/lemniscate.sha256) covers
  all tracked files. Its nested cubic dependency links to the same
  verified snapshot.
* The exchange lemma comes from `pi-exchange-complexity` at
  `32ca4913ccfd96603b6c83b9509111036f181c5b`. The adjacent-gap argument
  adapts its finite-order proof to rational weights.

The Apache license text for material from the two DollhouseMCP
projects is included in [licenses](licenses/Apache-2.0.txt).
