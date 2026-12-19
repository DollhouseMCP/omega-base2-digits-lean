import OmegaBase2.RatioMinors
import LemniscateDyadic.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Ratio-separated dyadic approximations to the lemniscate period -/

namespace QuadraticPi.OmegaBase2.Schedule

open Filter OAI.PiExponent LemniscateDataConstruction LemniscateInterpolationMatrix
open LemniscateExponentConditional LemniscateAnalyticRemainder
open LemniscateDyadic LemniscateDyadic.SiegelLandau
open scoped Topology

variable {k : ℕ}

/-- A written denominator of at least two makes the error strictly less than one. -/
theorem numerator_ne_zero {p : ℤ} {q : ℕ} {ν : ℝ} (hq : 2 ≤ q) (hν : 0 < ν)
    (h : |Lemniscate.Omega - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν)) : p ≠ 0 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have herr := h.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hq' (neg_neg_of_pos hν))
  intro hp
  rw [hp, Int.cast_zero, zero_div, sub_zero, abs_of_pos Lemniscate.Omega_pos] at herr
  exact (not_lt_of_ge period_bounds.1) (herr.trans (by norm_num))

private theorem dyadic_two_le {n : ℕ} (hn : 1 ≤ n) : 2 ≤ (2 : ℕ) ^ n := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn

/-- Dyadic clearing costs one extra 1/X. The estimate is simultaneous for every
truncation and every nonzero minor once the cheap labels are sparse enough. -/
theorem eventually_dyadic_minor_lower (hk : 8 ≤ k)
    (p : Fin (m k) → ℤ) (n : Fin (m k) → ℕ) (hn : ∀ i, 1 ≤ n i)
    (hsep : Adjacent hk (rationalLogWeights (fun i => 2 ^ n i))) :
    let s := scalarData hk
    let q := fun i => (2 : ℕ) ^ n i
    ∀ᶠ H : ℝ in atTop, ∀ (S : ℕ) (selection : Row s q H → Column s q H),
      (minor s p q S H selection).det ≠ 0 →
        -1 + (s.P.A : ℝ) * (1 - s.P.eta) - (arithmeticError s q (X k) + 1 / (X k : ℝ)) ≤
          Real.log ‖(minor s p q S H selection).det‖ / (rowCount s q H * H) := by
  intro s q
  have hq (i) : 2 ≤ q i := dyadic_two_le (hn i)
  have hw (i) := (logWeights_above_X hk q hsep i).le
  have hX : 0 < (X k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hθ : 0 < (s.B.theta : ℝ) := by exact_mod_cast s.B.theta_pos
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_cheap_label_card s q hq (scalar_certificate hk).1] with H hH hcard
  intro S selection hdet
  -- Cofactors are all one. The Gaussian integral determinant therefore
  -- retains the full base-two divisibility exponent (δ = 0).
  have hl := selected_minor_base_lower (δ := 0) 2 le_rfl p q (fun _ => 1) n hq
    (fun _ => le_rfl) (fun _ => (one_mul _).symm) (fun _ => by simp) zero_le_one
    (LemniscateAnalyticRowData.gridSide_one_le s) (by exact_mod_cast s.B.w0_pos)
    (by exact_mod_cast s.B.v0_pos) hθ (one_div_nonneg.mpr hθ.le) hH s.P.A_pos.le
    hX hw hcard selection hdet
  simpa only [sub_zero, one_mul, zero_mul, add_zero, arithmeticError, add_div, add_assoc,
    minor, rowCount, Row] using hl

/-- The two branches of the upper bound contradict the very same lower bound. -/
private theorem incompatible_bounds {ν x θ μ a b e c y η : ℝ}
    (hν : 0 ≤ ν) (hx : 0 ≤ x) (hμ : μ ≤ θ)
    (hη : 0 < η) (hsmall : 4 * η ≤ 1)
    (hgap : 4 * η < (ν + 1) * (x - θ) - (1 - θ))
    (hcost : a + b + e < 3 * η) (hc : 2 < c)
    (hl : -1 + x - a ≤ y) (hu : y ≤ b + e + max (-c) (-ν * (x - μ))) : False := by
  rcases le_total (-c) (-ν * (x - μ)) with h | h
  · rw [max_eq_right h] at hu
    linarith only [hl, hu, hcost, hgap, hη, mul_nonneg hν (sub_nonneg.mpr hμ)]
  · rw [max_eq_left h] at hu
    linarith only [hl, hu, hcost, hc, hsmall, hx, hη]

/-- At the exact schedule exponent, no ratio-separated tuple of written
dyadics approximates Ω. Neither reduction nor comparisons of values enter. -/
theorem ratio_tuple_exclusion (hk : 8 ≤ k) :
    ¬ ∃ (p : Fin (m k) → ℤ) (n : Fin (m k) → ℕ),
      let q := fun i => (2 : ℕ) ^ n i
      (∀ i, 1 ≤ n i) ∧
      (∀ i, |Lemniscate.Omega - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-(1 + (εStar k : ℝ)))) ∧
      Adjacent hk (rationalLogWeights q) := by
  rintro ⟨p, n, hn, herr, hsep⟩
  let q := fun i => (2 : ℕ) ^ n i
  let s := scalarData hk
  let ν := 1 + (εStar k : ℝ)
  have hq (i) : 2 ≤ q i := dyadic_two_le (hn i)
  have hT : 256 ≤ T k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hε : 0 < εStar k ∧ εStar k ≤ 1 := by
    have ht : (256 : ℚ) ≤ T k := by exact_mod_cast hT
    rw [εStar, t, ← mul_div_assoc, mul_one]
    have ht' : (0 : ℚ) < T k := by linarith
    exact ⟨by positivity, (div_le_iff₀ ht').mpr (by linarith)⟩
  have hν : 0 < ν := add_pos zero_lt_one (Rat.cast_pos.mpr hε.1)
  have hν₁ : ν + 1 ≤ 3 := by
    have he : (εStar k : ℝ) ≤ 1 := by exact_mod_cast hε.2
    dsimp only [ν]
    linarith
  have hp (i) : p i ≠ 0 := numerator_ne_zero (hq i) hν (herr i)
  have hw (i) := (logWeights_above_X hk q hsep i).le
  have hX : 0 < (X k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hcost := finite_cost_lt_two_eta hk ν 1 hν₁ q hw
  have hη : 0 < (η k : ℝ) := s.P.eta_pos
  have hsmall : 4 * (η k : ℝ) ≤ 1 := by
    have hb : LemniscateParameterMargin.budget s.P ≤ 1 / 4 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith only [(parameter_budget hk).trans hb]
  have hgap : 4 * (η k : ℝ) < (ν + 1) *
      ((s.P.A : ℝ) * (1 - s.P.eta) - (s.B.theta : ℝ)) - (1 - (s.B.theta : ℝ)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hg⟩ := shape hk
    rw [show ν + 1 = 2 + (εStar k : ℝ) by unfold ν; ring]
    unfold G x at hg
    change 4 * (η k : ℝ) < (2 + (εStar k : ℝ)) *
      ((A k : ℝ) * (1 - (η k : ℝ)) - (θ k : ℝ)) - (1 - (θ k : ℝ))
    exact_mod_cast hg
  -- Only now, after fixing the tuple, choose a common threshold for the
  -- arithmetic bound, the vanishing remainder, and the collision rate.
  have hlim : 3 < collisionLimit s := (scalar_certificate hk).2.2
  have he := (tendsto_remainder s q hq).eventually (Iio_mem_nhds hη)
  have hc := (tendsto_collisionRate s q hq).eventually
    (Ioi_mem_nhds (show 2 < collisionLimit s from lt_trans (by norm_num) hlim))
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    ((eventually_dyadic_minor_lower hk p n hn hsep).and (he.and hc))
  obtain ⟨H, hHL, hH, S, hS, selection, _, hdet⟩ := cofinal_minors hk p q hp hq hsep ⌈L⌉₊
  obtain ⟨hl, hr, hcol⟩ := hL H ((Nat.le_ceil L).trans (by exact_mod_cast hHL))
  have hSr : (H : ℝ) ≤ (S : ℝ) * s.B.v0 := by exact_mod_cast hS
  have hμ := (mean_bounds s q hq H (Nat.cast_pos.mpr hH)).2
  -- analytic_bound uses monomial_growth for the cleared columns at cost 1000.
  have hu := analytic_bound ν hν.le s p q (X k) hq hX hw herr H hH S hSr selection hdet
  change remainder s q H < (η k : ℝ) at hr
  have hx := mul_nonneg s.P.A_pos.le (sub_nonneg.mpr s.P.eta_lt_one.le)
  exact incompatible_bounds hν.le hx hμ hη hsmall hgap
    (by linarith only [hcost, hr]) hcol (hl S selection hdet) hu

/-- Choose the explicit dyadic scale for a prescribed exponent increment.
The comparison works for every positive ε, in particular for 0 < ε ≤ 1. -/
theorem ratio_tuple_exclusion_of_epsilon {ε : ℝ} (hε : 0 < ε) :
    let k := max 8 ⌈Real.logb 2 (128 / ε)⌉₊
    let hk : 8 ≤ k := le_max_left _ _
    ¬ ∃ (p : Fin (m k) → ℤ) (n : Fin (m k) → ℕ),
      let q := fun i => (2 : ℕ) ^ n i
      (∀ i, 1 ≤ n i) ∧
      (∀ i, |Lemniscate.Omega - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-(1 + ε))) ∧
      Adjacent hk (rationalLogWeights q) := by
  intro k hk
  have hlog : Real.logb 2 (128 / ε) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hpow := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < 128 / ε)).mp hlog
  rw [Real.rpow_natCast] at hpow
  have hscale : (εStar k : ℝ) ≤ ε := by
    rw [εStar, t, ← mul_div_assoc, mul_one, T]
    push_cast
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hε).mp hpow
  rintro ⟨p, n, hn, herr, hsep⟩
  apply ratio_tuple_exclusion hk
  refine ⟨p, n, hn, ?_, hsep⟩
  intro i
  have hq : (1 : ℝ) ≤ ((2 : ℕ) ^ n i : ℕ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ (2 : ℕ)) (dyadic_two_le (hn i)))
  exact (herr i).trans (Real.rpow_le_rpow_of_exponent_le hq (by linarith only [hscale]))

end QuadraticPi.OmegaBase2.Schedule
