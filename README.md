# Binary digit changes of the lemniscate period

[Paper (PDF)](paper/main.pdf) · [Lean repository](https://github.com/DollhouseMCP/omega-base2-digits-lean) · [Reproduction guide](paper/REPRODUCIBILITY.md) · [AI methodology](paper/AI-METHODOLOGY.md) · [Verification receipts](paper/AXIOM-AND-REPLAY-RECEIPTS.txt)

## Milestone 3 · Quantitative digit changes

Let $\Omega=2\int_0^1(1-x^4)^{-1/2}\,dx$. Write
$d_i=\lfloor 2^i\Omega\rfloor\bmod 2$ for $i\ge1$ and
$C_\Omega(N)=\#\{1\le i<N:d_i\ne d_{i+1}\}$.
For every natural number $N$ with $\lfloor\log_2 N\rfloor\ge2^{72}$,
[**`QuadraticPi.OmegaBase2.Schedule.omega_binary_digitChanges_lower`**](OmegaBase2/DigitChanges.lean)
proves

$$
 C_\Omega(N)\ \ge\ 2^{-17}
 \frac{(\log N)^{5/4}}{(\log\log N)^{3/4}}.
$$

Unsubscripted logarithms are natural. The same module gives the eventual
bound and $C_\Omega(N)/\log N\to\infty$. We make no optimality claim for
the exponent. The [companion note](docs/companion-note.md)
gives the proof, exact declarations, comparisons and verification steps.

## Milestone 2 · Tuple exclusion

The input to the digit argument is
[`QuadraticPi.OmegaBase2.Schedule.ratio_tuple_exclusion`](OmegaBase2/RatioTupleExclusion.lean).
Fix $k\ge 8$, $T=2^k$, $m=100kT^2$, $d=32km$ and $D=2^d$.
Write $\varepsilon_*=128/T$. There are **no** $m$ written pairs
$(p_i,q_i)$ with $p_i\in\mathbb Z$, $q_i=2^{n_i}$ and $n_i\ge1$ satisfying
all three conditions

$$
\left|\Omega-\frac{p_i}{q_i}\right|\le q_i^{-(1+\varepsilon_*)},
\qquad D<w_1,\qquad D w_i<w_{i+1},
\qquad w_i=\lceil\log q_i\rceil .
$$

The logarithm is natural. Fractions may be unreduced and different entries
may represent the same value. The approximation forces $p_i\ne0$ because
the error is less than one and $\Omega\ge2$. For any real $\varepsilon>0$,
`ratio_tuple_exclusion_of_epsilon` uses
$k=\max(8,\lceil\log_2(128/\varepsilon)\rceil)$ and the error exponent
$1+\varepsilon$. The fixed-$k$ theorem uses $\varepsilon_*$ directly.

## Milestone 1 · Cofinal nonzero minors

[`Schedule.cofinal_minors`](OmegaBase2/RatioMinors.lean) takes nonzero integer
numerators and arbitrary integer denominators $q_i\ge2$ with the same
first and adjacent log-weight inequalities. For every lower cutoff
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
* [RatioMinors](OmegaBase2/RatioMinors.lean) combines these results and
  bounds the arithmetic and analytic costs by $E_a+E_b<2t^2$ at
  $t=1/T$, $X=(8m+16)T^2+1$.
* [RatioTupleExclusion](OmegaBase2/RatioTupleExclusion.lean) waits until
  the cheap-label count is small enough, $e_H<t^2$ and $c_H>2$. It then
  chooses one nonzero minor. Gaussian integer clearing with base two and
  cofactor one gives the lower bound on its normalized log modulus.
  The analytic upper bound uses the cleared monomial growth estimate.
  The total error is below $3t^2$, too small for either the collision
  branch or the displacement branch with gap $G>4t^2$.
* [DigitChanges](OmegaBase2/DigitChanges.lean) marks blocks with fewer than
  $T/256$ internal changes. With $\ell=d+3$, more than $m\ell$ marks
  would give an excluded tuple at one-based ranks
  $\ell+1,2\ell+1,\ldots,m\ell+1$. An integer scale choice gives the explicit rate.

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
boundaries, nonzero numerators, and repeated rational values at the
actual tuple dimension. It also tests the unreduced pair
$(p,2^n),(2p,2^{n+1})$ against the exclusion signature and independently
rules out its adjacent gap. Digit controls cover terminating and periodic
expansions, run endpoints, the selected ranks and the threshold $J=2^{72}$.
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
