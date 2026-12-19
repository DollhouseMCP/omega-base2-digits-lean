import OmegaBase2

open QuadraticPi OmegaBase2 OmegaBase2.Schedule SeparatedWeightPA
open LemniscateInterpolationMatrix

/- Exact finite checks. Keep the huge powers 2^d symbolic. -/
example : T 8 = 256 ∧ m 8 = 52428800 ∧ d 8 = 13421772800 ∧
    X 8 = 27487791742977 ∧ m 8 * (d 8+3) = 703687441933926400 ∧
    X 8 < T 8^7 ∧ 3*m 8+7+16*8*(m 8+3) < d 8 := by decide

example : G 8 = 7438976 / 4294967296 := by
  norm_num [G, εStar, x, A, θ, η, t, T]

example : T 11 = 2048 ∧ m 11 = 4613734400 ∧ d 11 = 1624034508800 ∧
    X 11 = 154811237257969665 ∧ m 11 * (d 11+3) = 7492863880051503923200 ∧
    X 11 < T 11^7 ∧ 3*m 11+7+16*11*(m 11+3) < d 11 := by decide

example : G 11 = 492572800 / 17592186044416 := by
  norm_num [G, εStar, x, A, θ, η, t, T]

example : T 14 = 16384 ∧ m 14 = 375809638400 ∧ d 14 = 168362718003200 ∧
    X 14 = 807045053229087850497 ∧ m 14 * (d 14+3) = 63272332172824889471795200 ∧
    X 14 < T 14^7 ∧ 3*m 14+7+16*14*(m 14+3) < d 14 := by decide

example : G 14 = 31656542336 / 72057594037927936 := by
  norm_num [G, εStar, x, A, θ, η, t, T]

example : T 17 = 131072 ∧ m 17 = 29205777612800 ∧ d 17 = 15887943021363200 ∧
    X 17 = 4014011510439473309548545 ∧ m 17 * (d 17+3) = 464019730606771426315101798400 ∧
    X 17 < T 17^7 ∧ 3*m 17+7+16*17*(m 17+3) < d 17 := by decide

example : G 17 = 2027073831040 / 295147905179352825856 := by
  norm_num [G, εStar, x, A, θ, η, t, T]

example : ¬ (8 ≤ (7 : ℕ)) := by decide
example : εStar 8 = 1/2 ∧ εStar 7 = 1 := by norm_num [εStar, t, T]
example : ¬ (4 * t 2 ^ 2 < G 2) := by norm_num [G, εStar, x, A, θ, η, t, T]

-- Strict first and subsequent gaps reject equality.
example {k : ℕ} (hk : 8 ≤ k) : ¬ Adjacent hk (fun _ => D k) :=
  fun h => lt_irrefl _ h.1

example {k : ℕ} (hk : 8 ≤ k) (w : Fin (m k) → ℚ)
    (i j : Fin (m k)) (h : i.val + 1 = j.val) (heq : w j = D k * w i) :
    ¬ Adjacent hk w := fun a => (a.2 i j h).ne heq.symm

private def toy : BaseData where
  m := 2
  K := 4
  w0 := 1
  v0 := 1
  theta := 1/4
  m_pos := by decide
  K_pos := by decide
  w0_pos := by norm_num
  v0_pos := by norm_num
  theta_pos := by norm_num
  theta_lt_one := by norm_num
  fiber_volume := by norm_num
  total_volume := by norm_num

-- Admissible uninflated volumes alone cannot certify the two original margins.
example : ¬ Margins toy (fun _ => 1) (1/3) := by
  intro h
  have hv := h.volume
  norm_num [toy] at hv

-- A four-point Gaussian grid with two equal fractions, including the unreduced second pair.
example (p : ℤ) (n : ℕ) (hp : p ≠ 0) :
    (p : ℚ) / 2^n = ((2*p : ℤ) : ℚ) / 2^(n+1) ∧
    CoordinatewiseDistinct (centersForEPA toy 2 rfl ![p, 2*p]
      (fun i => 2 ^ (![n, n+1] i))) := by
  constructor
  · push_cast
    rw [pow_succ]
    field_simp
  · apply dyadic_centers_distinct
    intro i
    change Fin 2 at i
    fin_cases i <;> simp [hp]

example : ¬ CoordinatewiseDistinct (centersForEPA toy 2 rfl ![0, 2] ![2, 4]) := by
  intro h
  have he : (0 : Fin 4) = 1 := h (0 : Fin 2) (a₁ := (0 : Fin 4)) (a₂ := (1 : Fin 4))
    (by simp [centersForEPA, LemniscateDeterminant.centers, LemniscateArithmetic.center])
  exact absurd he (by decide)

-- On the actual schedule, every coordinate can represent 1. The written
-- exponents are free to grow as fast as the adjacent inequalities require.
open LemniscateExponentConditional in
example {k : ℕ} (hk : 8 ≤ k) (n : Fin (m k) → ℕ) (hn : ∀ i, 1 ≤ n i)
    (hsep : Adjacent hk (rationalLogWeights (fun i => 2 ^ n i))) :
    let s := scalarData hk
    let q := fun i => (2 : ℕ) ^ n i
    let p := fun i => (q i : ℤ)
    (∀ i, (p i : ℚ) / q i = 1) ∧
    ∀ L : ℕ, ∃ H : ℕ, L ≤ H ∧ 0 < H ∧
      ∃ S : ℕ, (H : ℚ) ≤ (S : ℚ) * s.B.v0 ∧
        ∃ selection : Row s q H → Column s q H, Function.Injective selection ∧
          (minor s p q S H selection).det ≠ 0 := by
  intro s q p
  have hq (i) : 2 ≤ q i := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (hn i)
  have hpos (i) : 0 < q i := lt_of_lt_of_le (by decide) (hq i)
  have hp (i) : p i ≠ 0 := Int.ofNat_ne_zero.mpr (hpos i).ne'
  refine ⟨?_, cofinal_minors hk p q hp hq hsep⟩
  intro i
  rw [show (p i : ℚ) = q i by simp [p]]
  exact div_self (by exact_mod_cast (hpos i).ne')

-- The first two entries have equal value. Consecutive exponents cannot
-- satisfy the gaps. Check the exclusion's input type, without assuming
-- that any tuple satisfies the conjunction it rules out.
example {k : ℕ} (hk : 8 ≤ k) (p : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    let P := fun i : Fin (m k) => if i.val = 0 then p else 2*p
    let N := fun i : Fin (m k) => if i.val = 0 then n else n+1
    let q := fun i => (2 : ℕ) ^ N i
    (∃ i j, i ≠ j ∧ (P i : ℚ) / q i = (P j : ℚ) / q j) ∧
    ¬ ((∀ i, |Lemniscate.Omega - (P i : ℝ) / q i| ≤
        (q i : ℝ) ^ (-(1 + (εStar k : ℝ)))) ∧ Adjacent hk (rationalLogWeights q)) := by
  intro P N q
  constructor
  · have hm := (dimension_bounds hk).1
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, ?_⟩
    change (p : ℚ) / ((2 : ℕ)^n : ℕ) = ((2*p : ℤ) : ℚ) / ((2 : ℕ)^(n+1) : ℕ)
    push_cast
    rw [pow_succ]
    field_simp
  · rintro ⟨herr, hsep⟩
    apply ratio_tuple_exclusion hk
    refine ⟨P, N, ?_, herr, hsep⟩
    intro i
    unfold N
    split <;> omega

-- Even for an unreduced pair the approximation alone excludes p = 0.
example (k n : ℕ) (p : ℤ) (hn : 1 ≤ n)
    (herr : |Lemniscate.Omega - (p : ℝ) / ((2 : ℕ)^n : ℕ)| ≤
      (((2 : ℕ)^n : ℕ) : ℝ) ^ (-(1 + (εStar k : ℝ)))) : p ≠ 0 := by
  have hq : 2 ≤ (2 : ℕ)^n := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hn
  exact numerator_ne_zero hq (by unfold εStar t T; positivity) herr
