import OmegaBase2.RatioParameters
import OmegaBase2.RatioInterpolation
import LemniscateDyadic.SiegelLandauAnalytic

/-! # The ratio schedule on the actual weighted matrix -/
namespace QuadraticPi.OmegaBase2.Schedule

open OAI.PiExponent SeparatedWeightPA LemniscateDataConstruction
open LemniscateInterpolationMatrix LemniscateExponentConditional

/-- Adapted from the Siegel–Landau finite cost calculation at the new dimension.
For the dyadic application take ν = 1 + εStar and U = 1. -/
theorem finite_cost_lt_two_eta {k : ℕ} (hk : 8 ≤ k)
    (ν U : ℝ) (hνU : ν + U ≤ 3)
    (q : Fin (m k) → ℕ)
    (hw : ∀ i, (X k : ℝ) ≤ MatrixArithmetic.logWeights q i) :
    arithmeticError (scalarData hk) q (X k) + U / (X k) +
      LemniscateDyadic.SiegelLandau.boundedAnalyticCost (scalarData hk) ν (X k) <
        2 * (η k : ℝ) := by
  let d := scalarData hk
  let m := m k
  let t : ℝ := t k
  let X : ℝ := X k
  have hX : 0 < X := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hT : 0 < (T k : ℝ) := by unfold T; positivity
  have ht : 0 < t := by simp only [t, Schedule.t, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]; positivity
  have hK : (d.B.K : ℝ) ≤ (2 : ℝ)^m := by
    have hc : 0 ≤ C k := by
      have h := (shape hk).2.2.2.2.1
      unfold η at h
      nlinarith
    have h := (grid_bounds hk).2.2.trans (pow_le_pow_left₀ hc (shape hk).2.2.2.2.2.1 _)
    change (K k : ℝ) ≤ (2 : ℝ)^m
    exact_mod_cast h
  have hlogK := Real.log_le_log (show 0 < (d.B.K : ℝ) by exact_mod_cast d.B.K_pos) hK
  rw [Real.log_pow] at hlogK
  have hlog₂ := Real.log_two_lt_d9
  have hlog : Real.log (256 * (d.B.K : ℝ)) ≤ (m : ℝ) + 8 := by
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (show d.B.K ≠ 0 by have := d.B.K_pos; omega)),
      show (256 : ℝ) = 2^8 by norm_num, Real.log_pow]
    have hh := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith) (Nat.cast_nonneg m)
    norm_num
    linarith
  have hsum : ∑ i, 1 / MatrixArithmetic.logWeights q i ≤ (m : ℝ) / X := by
    calc
      _ ≤ ∑ _i : Fin m, 1 / X := Finset.sum_le_sum fun i _ =>
        one_div_le_one_div_of_le hX (hw i)
      _ = _ := by simp [div_eq_mul_inv]
  have hc : Arithmetic.lcmConstant * (∑ i, 1 / MatrixArithmetic.logWeights q i) ≤ 6 * ((m : ℝ) / X) :=
    mul_le_mul LemniscateDyadic.SiegelLandau.lcm_bound hsum (Finset.sum_nonneg fun i _ => one_div_nonneg.mpr (hX.le.trans (hw i)))
      (by norm_num)
  have hθ : (d.B.theta : ℝ) ≤ 1 := by exact_mod_cast d.B.theta_lt_one.le
  have hmin : (8 * (m : ℝ) + 16) / t^2 < X := by
    simp only [t, Schedule.t, X, Schedule.X, m]
    push_cast
    rw [one_div, inv_pow, div_inv_eq_mul]
    exact lt_add_one _
  have hrem : 6 * ((m : ℝ) / X) + ((d.B.theta : ℝ) + U + ν +
      Real.log (256 * (d.B.K : ℝ))) / X < t^2 := by
    rw [← mul_div_assoc, ← add_div]
    apply (div_lt_iff₀ hX).2
    have hh := (div_lt_iff₀ (pow_pos ht _)).mp hmin
    linarith only [hh,hθ,hνU,hlog,(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hi : (Arithmetic.lcmConstant / (d.B.theta : ℝ) * d.B.m + Real.log 2) / (d.B.v0 : ℝ) +
      1000 * (d.B.K : ℝ) / (d.B.w0 : ℝ) < (η k : ℝ) := initial_margin hk
  rw [show t^2 = (η k : ℝ) by rw [η, Rat.cast_pow]] at hrem
  unfold arithmeticError LemniscateDyadic.SiegelLandau.boundedAnalyticCost
  simp only [add_div] at hrem
  simp only [div_eq_mul_inv, one_mul] at hi hc hrem ⊢
  linarith only [hi, hc, hrem]

theorem finite_cost_margin {k : ℕ} (hk : 8 ≤ k)
    (ν U : ℝ) (hνU : ν + U ≤ 3)
    (q : Fin (m k) → ℕ)
    (hw : ∀ i, (X k : ℝ) ≤ MatrixArithmetic.logWeights q i) :
    arithmeticError (scalarData hk) q (X k) + U / (X k) +
      LemniscateDyadic.SiegelLandau.boundedAnalyticCost (scalarData hk) ν (X k) <
        2 * LemniscateParameterMargin.budget (parameters hk) :=
  (finite_cost_lt_two_eta hk ν U hνU q hw).trans_le
    (mul_le_mul_of_nonneg_left (parameter_budget hk) (by norm_num))

theorem logWeights_above_X {k : ℕ} (hk : 8 ≤ k) (q : Fin (m k) → ℕ)
    (hw : Adjacent hk (rationalLogWeights q)) :
    ∀ i, (X k : ℝ) < MatrixArithmetic.logWeights q i := by
  intro i
  rw [← rationalLogWeights_cast]
  have hx := (threshold_bounds hk).1.trans (threshold_bounds hk).2
  exact_mod_cast (show (X k : ℚ) < rationalLogWeights q i from
    (Nat.cast_lt.mpr hx).trans (above_D hk hw i))

/-- For every written tuple the ratio conditions suffice for arbitrarily large
nonzero minors. The selection uses the original elliptic and logarithmic cutoffs. -/
theorem cofinal_minors {k : ℕ} (hk : 8 ≤ k)
    (p : Fin (m k) → ℤ) (q : Fin (m k) → ℕ)
    (hp : ∀ i, p i ≠ 0) (hq : ∀ i, 2 ≤ q i)
    (hw : Adjacent hk (rationalLogWeights q)) :
    let s := scalarData hk
    ∀ L : ℕ, ∃ H : ℕ, L ≤ H ∧ 0 < H ∧
      ∃ S : ℕ, (H : ℚ) ≤ (S : ℚ) * s.B.v0 ∧
        ∃ selection : Row s q H → Column s q H, Function.Injective selection ∧
          (minor s p q S H selection).det ≠ 0 := by
  intro s L
  have hpos : ∀ i, 0 < rationalLogWeights q i := fun i =>
    (Nat.cast_nonneg _).trans_lt (above_D hk hw i)
  obtain ⟨R, hR, H₀, h⟩ := exists_selectedMinor_of_surjective s.B s.N s.square
    p q hp hq (margins hk _ hpos) (gaps hk hw) (theta_margin hk)
  obtain ⟨H, hL, hH, hdiv⟩ := exists_large_multiple R H₀ (max L 1) hR
  refine ⟨H, (le_max_left L 1).trans hL, (le_max_right L 1).trans hL,
    ⌈(H : ℚ) / s.B.v0⌉₊, (div_le_iff₀ s.B.v0_pos).mp (Nat.le_ceil _), ?_⟩
  exact h H hH hdiv _ le_rfl

end QuadraticPi.OmegaBase2.Schedule
