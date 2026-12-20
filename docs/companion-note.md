# Binary digit changes of the lemniscate period

[Paper (PDF)](../paper/main.pdf) · [Reproduction guide](../paper/REPRODUCIBILITY.md)

## Result

Fix the integral normalization used by `QuadraticPi.Lemniscate.Omega`,

$$
\Omega=2\int_0^1\frac{dt}{\sqrt{1-t^4}}.
$$

For $i\ge1$ let $d_i=\lfloor 2^i\Omega\rfloor\bmod 2$. The convention chooses
trailing zeros at dyadics. Put $C_\Omega(N)=\#\{1\le i<N:d_i\ne d_{i+1}\}$.
This counts edges among the first $N$ fractional digits. In particular
$C_\Omega(0)=C_\Omega(1)=0$. All unsubscripted logarithms are natural.

**Theorem.** For every natural number $N$ with $J=\lfloor\log_2 N\rfloor\ge 2^{72}$,

$$
\boxed{\displaystyle C_\Omega(N)\ \ge\ 2^{-17}\frac{(\log N)^{5/4}}{(\log\log N)^{3/4}}.}
$$

The proof bounds the number of dyadic blocks that have few changes. The cost
of discarding those blocks depends on the logarithm of the separation factor
in the approximation theorem. This is what permits an explicit digit threshold
even though the minor construction has a tuple-dependent cutoff.

## From approximation to counting

### The input from Milestones 1 and 2

For an integer $k\ge8$ set

$$
T=2^k,\quad \varepsilon_*=128/T,\quad m=100kT^2,\quad
d=32km,\quad D=2^d,\quad \ell=d+3.
$$

For a written pair $(p,q)=(p,2^n)$ with $p\in\mathbb Z$ and $n\ge1$,
let $w=\lceil\log q\rceil$. Milestone 2 excludes a tuple of $m$ such pairs
with errors at most $q^{-(1+\varepsilon_*)}$, initial weight $w_1>D$ and
successive weights $w_{i+1}>Dw_i$. Reduction and distinct rational values
are unnecessary. This matters because a long run specifies the denominator
before any cancellation.

Milestone 1 gives arbitrarily large nonzero minors for the separated weights
and nonzero numerators. It charges derivative words using the enlarged
elliptic weight $w_0$ while retaining the original $v_0$ for contacts and jets.
Basis exchange supplies the separation needed for the curve inequality.
Milestone 2 first fixes the tuple, then chooses a minor past both the
arithmetic and analytic thresholds. Base-two divisibility and the analytic
upper bound contradict each other on that same minor.

### Runs and their denominators

Block $j$ consists of the digit positions $[2^j,2^{j+1})$. Its internal
changes have left positions in $[2^j,2^{j+1}-1)$. Write $c_j$ for their
number and mark the block if $c_j<T/256$. Exactly $c_j+1$ runs end in
the block, counting the final digit as the last run end. Assign each digit
to the first run end at or after it. For a marked block the number of
fibres is at most $T/256=2^{k-8}$.

We need the run estimate only for $j\ge\ell\ge k$. By pigeonhole a fibre
contains at least

$$
s=2^{j-(k-8)}=\frac{256\cdot 2^j}{T}=\varepsilon_*2^{j+1}
$$

digits. From its minimum through the next $s-1$ positions no change can
precede the common run end. Write the first of those positions as $n+1$.
Then $2^j-1\le n<2^{j+1}$, so $s>\varepsilon_* n$.

Put $F_i=\lfloor 2^i\Omega\rfloor$. Repeatedly applying
$F_{i+1}=2F_i+d_{i+1}$ to a run of digit $b$ gives
$F_{n+s}+b=2^s(F_n+b)$. Take $p=F_n+b$. For zeros the approximation
is from below with error strictly less than $2^{-(n+s)}$. For ones the
error from above is at most $2^{-(n+s)}$. The weak inequality is sharp
for general inputs, as the control at $3/8$ shows. Both cases give

$$
\left|\Omega-\frac{p}{2^n}\right|
 \le 2^{-(n+s)}\le(2^n)^{-(1+\varepsilon_*)}.
$$

### Why the first selected rank is $\ell+1$

If more than $m\ell$ indices in $[0,J)$ were marked, select one-based
ranks $\ell+1,2\ell+1,\ldots,m\ell+1$ in increasing order. The first
selected index is at least $\ell$ and consecutive selected indices differ
by at least $\ell$. In particular we never ask for a positive denominator
exponent from the block containing just the first digit.

The left endpoint $n=2^j-1$ is possible. Since $j\ge2$ we have
$n\ge(3/4)2^j$. Using $2/3<\log 2<1$ gives

$$
 2^j/2 < \lceil n\log 2\rceil < 3\cdot 2^j.
$$

Now $2^\ell=8D$. The first weight exceeds $4D$ and each ratio
$w_{i+1}/w_i$ exceeds $8D/6>D$. The selected approximations contradict
the tuple exclusion. Thus at most $m\ell$ blocks are marked. Internal
edges from different blocks are disjoint. Ignoring edges between blocks
therefore gives, for every $2^J\le N$,

$$
 C_\Omega(N)\ge \frac{T}{256}(J-m\ell)_+,\qquad
 m\ell=320000k^3T^4+300kT^2\le320001k^3T^4.
$$

### An integer scale and the real constant

For $J=\lfloor\log_2 N\rfloor\ge2^{72}$ use the exact integer rule

$$
 L=\lfloor\log_2 J\rfloor,\qquad
 Q=\left\lfloor\frac{J}{2^{20}L^3}\right\rfloor,\qquad
 k=\left\lfloor\frac{\lfloor\log_2 Q\rfloor}{4}\right\rfloor .
$$

The choice of $L$ in the cubic term keeps this calculation in natural
numbers. Starting at $L=72$, induction using $(L+1)^3\le2L^3$ proves
$2^{52}L^3\le2^L$. Hence $Q\ge2^{32}$ and $8\le k\le L$.
The rounding inequalities give

$$
 2^{20} L^3 T^4\le J\le 2^{24} L^3 T^4.
$$

Since $2\cdot320001<2^{20}$, the loss satisfies $2m\ell<J$.
The finite bound now gives $JT\le512 C_\Omega(N)$.
At the boundary $J=2^{72}$ the rule yields $k=8$ and
$m\ell=703687441933926400$.

Write $y=\log N$, $z=\log y$. From $2^J\le N<2^{J+1}$ and
$2^L\le J$ one gets $0<y\le J\le2y$ and $L\le4z$ in this range.
All factors are positive. The comparison of fourth powers is

$$
 y^5\le J^5\le2^{24}L^3(JT)^4
 \le2^{30}z^3(512 C_\Omega(N))^4
 \le z^3(2^{17} C_\Omega(N))^4.
$$

The eventual statement follows by letting $J$ grow. For a direct proof
of $C_\Omega(N)/\log N\to\infty$, first fix $k$ so that $T/512$ exceeds
a prescribed real bound. Eventually $J\ge2m\ell$, so the finite bound
alone suffices.

## Prior art

| Source | Scope and relation to this theorem |
| --- | --- |
| [Yin-Kai Yu, December 2026, Theorem 1.1 and Corollary 1.4](https://arxiv.org/html/2612.06532v1) | For $\pi$ the restricted exponent is one in each fixed base and the change count grows faster than any multiple of $\log N$. Yu includes the edge starting at $N$, a difference of at most one. |
| [`pi-exchange-complexity`, revision `32ca4913`](https://github.com/DollhouseMCP/pi-exchange-complexity/tree/32ca4913ccfd96603b6c83b9509111036f181c5b) | `PiExchange.theoremC` and `theoremD` give ratio exclusion and the same exponents $5/4,3/4$ for $\pi$, uniformly over integer bases. The present project reuses basis exchange and specializes the counting argument to the binary digits of $\Omega$. |
| [G. V. and D. V. Chudnovsky, October 2026, Theorems A and B](https://arxiv.org/abs/2610.31112v1) | Ordinary irrationality exponent two for nonzero real CM elliptic periods under the stated rational curve and differential hypotheses, and $\mu(\Omega^n)=O(n\log(2n))$. The CM formalization specifies classical inputs. These estimates concern unrestricted denominators. |
| [G. V. Chudnovsky, October 2026, §3.2](https://arxiv.org/html/2610.26539v1#S3.SS2) | Proves $\mu(\Omega)=2$. Proposition 3.2 uses product separation in the cubic curve argument. Its frozen source supplies the underlying geometry and determinant machinery. The adjacent-ratio proof changes the derivative cost and applies basis exchange. |
| [`lemniscate-partly-smooth`, revision `81293145`](https://github.com/DollhouseMCP/lemniscate-partly-smooth/tree/812931454528363fd8485e6e27dd76af69b1d962) | Qualitative dyadic run bounds and an explicit partly-smooth exclusion with a product of earlier weights. That product can outgrow every fixed adjacent ratio. The pinned code supplies arithmetic and analytic estimates for the present proof. |

## Open boundaries

* This is a lower bound in base two only. We establish neither an asymptotic equivalent nor optimality of $5/4$. The logarithmic divisor remains in the result.
* The explicit digit threshold concerns a count. The exclusion concerns tuples and gives no effective last exceptional denominator for an individual approximation.
* No normality, Hamming weight estimate or Weyl sum bound is asserted.

## Theorem-to-declaration map

All names below have prefix `QuadraticPi.OmegaBase2.Schedule.`. The signatures
use the source notation with implicit section parameters displayed explicitly.
The period is always `QuadraticPi.Lemniscate.Omega`. The full audit of
all 60 public theorems is in [Axioms.lean](../Axioms.lean).

### [`OmegaBase2.RatioMinors`](../OmegaBase2/RatioMinors.lean)

```lean
theorem cofinal_minors {k : ℕ} (hk : 8 ≤ k)
    (p : Fin (m k) → ℤ) (q : Fin (m k) → ℕ)
    (hp : ∀ i, p i ≠ 0) (hq : ∀ i, 2 ≤ q i)
    (hw : Adjacent hk (rationalLogWeights q)) :
    let s := scalarData hk
    ∀ L : ℕ, ∃ H : ℕ, L ≤ H ∧ 0 < H ∧
      ∃ S : ℕ, (H : ℚ) ≤ (S : ℚ) * s.B.v0 ∧
        ∃ selection : Row s q H → Column s q H, Function.Injective selection ∧
          (minor s p q S H selection).det ≠ 0
```

### [`OmegaBase2.RatioTupleExclusion`](../OmegaBase2/RatioTupleExclusion.lean)

```lean
theorem ratio_tuple_exclusion {k : ℕ} (hk : 8 ≤ k) :
    ¬ ∃ (p : Fin (m k) → ℤ) (n : Fin (m k) → ℕ),
      let q := fun i => (2 : ℕ) ^ n i
      (∀ i, 1 ≤ n i) ∧
      (∀ i, |Lemniscate.Omega - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-(1 + (εStar k : ℝ)))) ∧
      Adjacent hk (rationalLogWeights q)

theorem ratio_tuple_exclusion_of_epsilon {ε : ℝ} (hε : 0 < ε) :
    let k := max 8 ⌈Real.logb 2 (128 / ε)⌉₊
    let hk : 8 ≤ k := le_max_left _ _
    ¬ ∃ (p : Fin (m k) → ℤ) (n : Fin (m k) → ℕ),
      let q := fun i => (2 : ℕ) ^ n i
      (∀ i, 1 ≤ n i) ∧
      (∀ i, |Lemniscate.Omega - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-(1 + ε))) ∧
      Adjacent hk (rationalLogWeights q)
```

### [`OmegaBase2.DigitChanges`](../OmegaBase2/DigitChanges.lean)

```lean
theorem runEnds_card (x : ℝ) (a b : ℕ) (hab : a < b) :
    (runEnds x a b).card = (changes x a (b-1)).card + 1

theorem binaryDigit_le_one (x : ℝ) (i : ℕ) : binaryDigit x i ≤ 1

theorem run_error (x : ℝ) (n s b : ℕ) (hb : b ≤ 1)
    (hr : ∀ i, n < i → i ≤ n+s → binaryDigit x i = b) :
    let p := ⌊(2 : ℝ)^n * x⌋ + (b : ℤ)
    let err := |x - (p : ℝ) / 2^n|
    err ≤ 1 / 2^(n+s) ∧ (b = 0 → err < 1 / 2^(n+s))

theorem long_run (x : ℝ) {a b s : ℕ} (hab : a < b) (hs : 0 < s)
    (h : ((changes x a (b-1)).card + 1) * s ≤ b-a) :
    ∃ u, a ≤ u ∧ u+s ≤ b ∧ ∀ i, u ≤ i → i < u+s → binaryDigit x i = binaryDigit x u

theorem marked_approximation {k j : ℕ} (x : ℝ) (hk : 8 ≤ k) (hj : spacing k ≤ j)
    (h : (internalChanges x j).card < T k / 256) :
    ∃ n : ℕ, 2^j ≤ n+1 ∧ n < 2^(j+1) ∧
      ∃ p : ℤ, |x - (p : ℝ) / ((2 : ℕ)^n : ℕ)| ≤
        (((2 : ℕ)^n : ℕ) : ℝ) ^ (-(1 + (εStar k : ℝ)))

theorem selectedBlock_spacing (S : Finset ℕ) {r ℓ : ℕ} (h : r * ℓ < S.card) :
    (∀ i, selectedBlock S h i ∈ S ∧ ℓ ≤ selectedBlock S h i) ∧
    ∀ a b : Fin r, a.val + 1 = b.val → selectedBlock S h a + ℓ ≤ selectedBlock S h b

theorem marked_card_le {k : ℕ} (hk : 8 ≤ k) (J : ℕ) :
    (marked Lemniscate.Omega k J).card ≤ m k * spacing k

theorem internalChanges_sum_le {J N : ℕ} (x : ℝ) (hN : 2^J ≤ N) :
    ∑ j ∈ range J, (internalChanges x j).card ≤ digitChanges x N

theorem digitChanges_lower_finite {k J N : ℕ} (hk : 8 ≤ k) (hN : 2^J ≤ N) :
    T k / 256 * (J - m k * spacing k) ≤ digitChanges Lemniscate.Omega N

theorem block_loss_le {k : ℕ} (hk : 8 ≤ k) :
    m k * spacing k ≤ 320001 * k^3 * T k^4

theorem digitScale_bounds {J : ℕ} (hJ : 2^72 ≤ J) :
    let k := digitScale J
    let L := Nat.log 2 J
    8 ≤ k ∧ 2 * (m k * spacing k) < J ∧ J ≤ 2^24 * L^3 * T k^4

theorem omega_binary_digitChanges_lower (N : ℕ) (hJ : 2^72 ≤ Nat.log 2 N) :
    (2 : ℝ)^(-17 : ℤ) * (Real.log N)^((5 : ℝ)/4) /
      (Real.log (Real.log N))^((3 : ℝ)/4) ≤ (digitChanges Lemniscate.Omega N : ℝ)

theorem omega_binary_digitChanges_eventually :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ)^(-17 : ℤ) * (Real.log N)^((5 : ℝ)/4) /
      (Real.log (Real.log N))^((3 : ℝ)/4) ≤ (digitChanges Lemniscate.Omega N : ℝ)

theorem omega_binary_digitChanges_superLog :
    Tendsto (fun N : ℕ => (digitChanges Lemniscate.Omega N : ℝ) / Real.log N) atTop atTop
```

## Verification and reproducibility

Use a fresh checkout of proof commit
`e4fb9b2f0f17033fc0701c3a1e32d17ac6656ed2`, elan, Python 3.11 or later,
Git, curl, tar, shasum and a Rust toolchain with Cargo. The
[toolchain](../lean-toolchain) selects Lean 4.34.1. The
[manifest](../lake-manifest.json) pins Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The dependency fetcher
checks the frozen cubic distribution and the lemniscate source manifest.
The project builds with `autoImplicit = false` and `warningAsError = true`.

Run these commands at the project root. On macOS prefix each Lake command
and the external replay script with `taskpolicy -b env LEAN_NUM_THREADS=2`.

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

[Controls.lean](../Controls.lean) checks the first two digit boundaries,
exact run errors, marked ranks, the threshold and the failure of the
consecutive-exponent gap independently of tuple exclusion. Each public
theorem must report exactly `[propext, Classical.choice, Quot.sound]`.
The [replay script](../scripts/check_external_kernel.sh) checks both
tool revisions, exports the ordered list from `Axioms.lean`, hashes the
export and runs Nanoda with every other axiom forbidden.

### Replay record

The local Milestone 3 replay checked **123,416 declarations with no errors**
for 60 endpoints. Both programs exited successfully. The export SHA-256 is
`dc52af0a587c1a2ac7c96205fff167bbc40ea0da52ceab7d60ee874ed3119a1c`.
Lean's checker also replayed all eight project modules. The printed types and
dependency records of the first 46 theorems agree byte for byte with the
Milestone 2 audit.

The [hosted workflow](../.github/workflows/lean.yml) repeats the build,
audit, controls, guard and independent replay on Ubuntu. The
[Milestone 3 pull request](https://github.com/DollhouseMCP/omega-base2-digits-lean/pull/5)
identifies the exact head and its run. In the linked job, the step
**Replay all public endpoints with Nanoda** records the full tool revisions,
ordered endpoints, export SHA-256, declaration count and both exit statuses.
