import OmegaBase2.RatioCurveInequality
import LemniscateDyadic.SiegelLandauParameters

/-!
# Explicit ratio parameters

The scalar polynomials and the square-grid construction follow
LemniscateDyadic.SiegelLandauParameters. The new dimension uses blocks
of T² factors, each worth at least two by Bernoulli's inequality.
All size and separation estimates below use this dimension.
-/
namespace QuadraticPi.OmegaBase2.Schedule

open OAI.PiExponent SeparatedWeightPA PAWeightGeometry LemniscateDataConstruction

def T (k : ℕ) := 2^k
def t (k : ℕ) : ℚ := 1 / T k
def εStar (k : ℕ) := 128 * t k
def m (k : ℕ) := 100 * k * T k ^ 2
def d (k : ℕ) := 32 * k * m k
def D (k : ℕ) := 2 ^ d k
def θ (k : ℕ) := 1 - 2*t k + 8*t k^2
def A (k : ℕ) := 1 - t k
def B (k : ℕ) := 1 - t k + t k^2
def C (k : ℕ) := 1 + t k - 2*t k^2
def η (k : ℕ) := t k^2
def x (k : ℕ) := A k * (1 - η k)
def G (k : ℕ) := (2 + εStar k) * (x k - θ k) - (1 - θ k)
def σ (k : ℕ) : ℚ := t k^2 / (16 * ((m k : ℚ) + 1))
def g (k : ℕ) := ⌊C k ^ (m k / 2)⌋₊
def K (k : ℕ) := g k ^ 2
def w0 (k : ℕ) := (B k ^ m k)⁻¹
def v0 (k : ℕ) := 4 * (K k : ℚ) * θ k ^ m k * w0 k
def X (k : ℕ) := (8 * m k + 16) * T k ^ 2 + 1
def Z (k : ℕ) := (1 + η k) ^ m k

variable {k : ℕ}

private theorem T_pos (k : ℕ) : 0 < T k := by unfold T; positivity
private theorem t_pos (k : ℕ) : 0 < t k := by unfold t; positivity [T_pos k]
private theorem η_pos (k : ℕ) : 0 < η k := pow_pos (t_pos k) _
private theorem Z_pos (k : ℕ) : 0 < Z k := by unfold Z; positivity [η_pos k]
private theorem σ_pos (k : ℕ) : 0 < σ k := by unfold σ; positivity [t_pos k]

private theorem T_lower (hk : 8 ≤ k) : 256 ≤ T k :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hk

private theorem t_upper (hk : 8 ≤ k) : t k ≤ 1/128 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast
    (show 128 ≤ T k from le_trans (by decide) (T_lower hk)))

theorem dimension_bounds (hk : 8 ≤ k) : 4 ≤ m k ∧ m k + 3 ≤ T k ^ 4 := by
  have h := T_lower hk
  have ht : k ≤ T k := (Nat.lt_two_pow_self).le
  have hsq : 1 ≤ T k ^ 2 := by nlinarith
  unfold m
  constructor
  · nlinarith
  · calc
      _ ≤ (100 * k + 3) * T k ^ 2 := by nlinarith
      _ ≤ T k ^ 2 * T k ^ 2 := by gcongr; nlinarith
      _ = _ := by ring

theorem exponent_slack (hk : 8 ≤ k) :
    3*m k + 7 + 16*k*(m k+3) < d k := by
  unfold d
  have hm := (dimension_bounds hk).1
  nlinarith [Nat.mul_le_mul_left k hm]

theorem threshold_bounds (hk : 8 ≤ k) : X k < T k ^ 7 ∧ T k ^ 7 < D k := by
  have h := T_lower hk
  obtain ⟨hm, hm'⟩ := dimension_bounds hk
  constructor
  · have h5 : 8*m k + 17 ≤ T k ^ 5 := by
      rw [show T k ^ 5 = T k ^ 4 * T k by ring]
      nlinarith
    unfold X
    calc
      _ < (8*m k + 17) * T k ^ 2 := by nlinarith
      _ ≤ T k ^ 5 * T k ^ 2 := Nat.mul_le_mul_right _ h5
      _ = _ := by ring
  · unfold T D d
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (by decide) (by nlinarith)

private theorem parameter_margins {t : ℚ} (ht : 0 < t) (ht₁ : t ≤ 1 / 128) :
    let θ := 1 - 2*t + 8*t^2
    let A := 1 - t
    let B := 1 - t + t^2
    let C := 1 + t - 2*t^2
    1/2 < θ ∧ θ < A ∧ 0 < A ∧ A < B ∧ B < 1 ∧ 1 + t^2 ≤ C ∧ C ≤ 2 ∧
    (1 + t^2) * A ≤ B ∧ (1 + t^2) * B ≤ C * θ ∧
    (1 + t^2) * (C * B) ≤ 1 ∧ (1 + t^2) * (C * θ) ≤ 1 ∧
    4 * t^2 < (2 + 128*t) * (A * (1 - t^2) - θ) - (1 - θ) := by
  dsimp
  have h2 : t^2 ≤ t / 128 := by
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  have h3 : t^3 ≤ t^2 / 128 := by
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht₁)]
  have h4 : t^4 ≤ t^3 / 128 := by
    nlinarith [mul_nonneg (pow_nonneg ht.le 3) (sub_nonneg.mpr ht₁)]
  have h5 : t^5 ≤ t^4 / 128 := by
    nlinarith [mul_nonneg (pow_nonneg ht.le 4) (sub_nonneg.mpr ht₁)]
  have h6 : t^6 ≤ t^5 / 128 := by
    nlinarith [mul_nonneg (pow_nonneg ht.le 5) (sub_nonneg.mpr ht₁)]
  have hp : 0 < t^2 := pow_pos ht _
  have hp3 : 0 ≤ t^3 := by positivity
  have hp4 : 0 ≤ t^4 := by positivity
  have hp5 : 0 ≤ t^5 := by positivity
  have hp6 : 0 ≤ t^6 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem shape (hk : 8 ≤ k) :
    1/2 < θ k ∧ θ k < A k ∧ A k < B k ∧ B k < 1 ∧
    1 + η k ≤ C k ∧ C k ≤ 2 ∧
    (1 + η k) * A k ≤ B k ∧ (1 + η k) * B k ≤ C k * θ k ∧
    (1 + η k) * (C k * B k) ≤ 1 ∧ (1 + η k) * (C k * θ k) ≤ 1 ∧
    4 * t k ^ 2 < G k := by
  obtain ⟨h, ha, _, rest⟩ := parameter_margins (t_pos k) (t_upper hk)
  exact ⟨h, ha, rest⟩

theorem dimension_margin (hk : 8 ≤ k) :
    10000 * ((m k : ℚ)+1) * (T k : ℚ)^4 < Z k := by
  have ht : (256 : ℚ) ≤ T k := by exact_mod_cast T_lower hk
  have hp : (0 : ℚ) < T k := by linarith
  have hm : (m k : ℚ) + 1 < (T k : ℚ)^4 := by
    exact_mod_cast (show m k + 1 < T k ^ 4 by have := (dimension_bounds hk).2; omega)
  have block : 2 ≤ (1 + η k)^(T k ^ 2) := by
    refine le_trans ?_ (one_add_mul_le_pow (a := η k) (by linarith [η_pos k]) (T k ^ 2))
    unfold η t
    push_cast
    field_simp
    norm_num
  calc
    _ < (T k : ℚ)^2 * (T k : ℚ)^4 * (T k : ℚ)^4 := by
      have : (10000 : ℚ) < (T k : ℚ)^2 := by nlinarith
      gcongr
    _ = (T k : ℚ)^10 := by ring
    _ ≤ (T k : ℚ)^100 := pow_le_pow_right₀ (by linarith) (by decide)
    _ = (2 : ℚ)^(100*k) := by unfold T; push_cast; rw [← pow_mul, mul_comm k]
    _ ≤ ((1+η k)^(T k^2))^(100*k) := pow_le_pow_left₀ (by norm_num) block _
    _ = Z k := by rw [← pow_mul, mul_comm (T k^2)]; rfl

private theorem small_eta (hk : 8 ≤ k) : η k ≤ 1/4 := by
  unfold η
  nlinarith [t_pos k, t_upper hk]

private theorem dimension_scaled (hk : 8 ≤ k) :
    10000 * ((m k : ℚ)+1) < Z k * η k ^ 2 := by
  have h := dimension_margin hk
  have ht : (0 : ℚ) < T k := by exact_mod_cast T_pos k
  unfold η t
  rw [← pow_mul, one_div_pow, ← div_eq_mul_one_div]
  exact (lt_div_iff₀ (by positivity)).mpr h

private theorem small_cost (hk : 8 ≤ k) :
    (12 * (m k : ℚ) + 1001) / Z k < η k := by
  apply (div_lt_iff₀ (Z_pos k)).mpr
  have h : η k ^ 2 ≤ η k := by nlinarith [η_pos k, small_eta hk]
  linarith only [dimension_scaled hk, Nat.cast_nonneg (α := ℚ) (m k),
    mul_le_mul_of_nonneg_left h (Z_pos k).le]

private theorem Z_large (hk : 8 ≤ k) : 4 < Z k := by
  have h := (div_lt_iff₀ (Z_pos k)).mp (small_cost hk)
  nlinarith [small_eta hk, Z_pos k, Nat.cast_nonneg (α := ℚ) (m k)]

private theorem θ_pos (hk : 8 ≤ k) : 0 < θ k := by linarith [(shape hk).1]
private theorem A_pos (hk : 8 ≤ k) : 0 < A k := (θ_pos hk).trans (shape hk).2.1
private theorem B_pos (hk : 8 ≤ k) : 0 < B k := (A_pos hk).trans (shape hk).2.2.1
private theorem C_large (hk : 8 ≤ k) : 1 < C k :=
  (lt_add_of_pos_right 1 (η_pos k)).trans_le (shape hk).2.2.2.2.1
private theorem w_pos (hk : 8 ≤ k) : 0 < w0 k := inv_pos.mpr (pow_pos (B_pos hk) _)

theorem grid_bounds (hk : 8 ≤ k) :
    1 ≤ K k ∧ C k ^ m k ≤ 4 * (K k : ℚ) ∧ (K k : ℚ) ≤ C k ^ m k := by
  have h := one_le_pow₀ (C_large hk).le (n := m k / 2)
  have hg : 1 ≤ g k := (Nat.one_le_floor_iff _).mpr h
  have hf : (g k : ℚ) ≤ C k ^ (m k / 2) := Nat.floor_le (zero_le_one.trans h)
  have hl : C k ^ (m k / 2) ≤ 2 * (g k : ℚ) := by
    have h1 : (1 : ℚ) ≤ g k := by exact_mod_cast hg
    have h2 : C k ^ (m k / 2) < (g k : ℚ) + 1 := Nat.lt_floor_add_one _
    linarith
  have heven : m k = m k / 2 * 2 := by
    have : 2 ∣ m k := by unfold m; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    omega
  have he : C k ^ m k = (C k ^ (m k / 2))^2 := by rw [← pow_mul, ← heven]
  refine ⟨one_le_pow₀ hg, ?_⟩
  rw [he, K, Nat.cast_pow]
  constructor
  · nlinarith
  · exact pow_le_pow_left₀ (by positivity) hf _

theorem weight_bounds (hk : 8 ≤ k) :
    1 < w0 k ∧ w0 k ≤ 2 ^ m k ∧ Z k ≤ v0 k ∧
    (K k : ℚ) / w0 k ≤ 1 / Z k ∧ (K k : ℚ) * θ k ^ m k ≤ 1 / Z k := by
  obtain ⟨hθ, ha, hb, hB, _, _, _, hbc, hcb, hcθ, _⟩ := shape hk
  obtain ⟨_, hl, hu⟩ := grid_bounds hk
  have hbp := B_pos hk
  have htp := θ_pos hk
  have hcp := zero_lt_one.trans (C_large hk)
  have hep := η_pos k
  have hm : 0 < m k := by have := (dimension_bounds hk).1; omega
  refine ⟨(one_lt_inv₀ (pow_pos hbp _)).mpr (pow_lt_one₀ hbp.le hB hm.ne'), ?_, ?_, ?_, ?_⟩
  · rw [w0, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by rw [inv_eq_one_div, div_le_iff₀ hbp]; linarith) _
  · rw [v0, w0, ← div_eq_mul_inv, le_div_iff₀ (by positivity), Z, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hbc _).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hl (by positivity))
  · rw [w0, div_inv_eq_mul, le_div_iff₀ (Z_pos k), mul_comm _ (Z k)]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hu (by positivity)) (Z_pos k).le) ?_
    rw [Z, ← mul_pow, ← mul_pow]
    exact pow_le_one₀ (by positivity) hcb
  · rw [le_div_iff₀ (Z_pos k), mul_comm _ (Z k)]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hu (by positivity)) (Z_pos k).le) ?_
    rw [Z, ← mul_pow, ← mul_pow]
    exact pow_le_one₀ (by positivity) hcθ

private theorem volume_quarter (hk : 8 ≤ k) :
    (K k : ℚ) * (w0 k / v0 k) * θ k ^ m k = 1/4 := by
  have hK : (0 : ℚ) < K k := by exact_mod_cast (grid_bounds hk).1
  have hw := w_pos hk
  have ht := θ_pos hk
  unfold v0
  field_simp

private theorem v_pos (hk : 8 ≤ k) : 0 < v0 k := (Z_pos k).trans_le (weight_bounds hk).2.2.1

private theorem fibre_small (hk : 8 ≤ k) : (K k : ℚ) * θ k ^ m k < 1/4 :=
  (weight_bounds hk).2.2.2.2.trans_lt (one_div_lt_one_div_of_lt (by norm_num) (Z_large hk))

abbrev baseData (hk : 8 ≤ k) : BaseData where
  m := m k
  K := K k
  w0 := w0 k
  v0 := v0 k
  theta := θ k
  m_pos := by have := (dimension_bounds hk).1; omega
  K_pos := (grid_bounds hk).1
  w0_pos := w_pos hk
  v0_pos := v_pos hk
  theta_pos := θ_pos hk
  theta_lt_one := by obtain ⟨_, ha, hb, hc, _⟩ := shape hk; exact ha.trans (hb.trans hc)
  fiber_volume := (fibre_small hk).trans (by norm_num)
  total_volume := by rw [volume_quarter hk]; norm_num

private theorem slack (hk : 8 ≤ k) :
    3 * σ k < η k ∧ (1+3*σ k)^(m k+1) < 4 := by
  have hs := σ_pos k
  have he := η_pos k
  have h : ((m k : ℚ)+1) * (3*σ k) = 3*η k/16 := by
    unfold σ η
    field_simp
  have hsmall : 3*σ k < η k := by nlinarith [Nat.cast_nonneg (α := ℚ) (m k)]
  have ht := small_eta hk
  have hl : 1/2 ≤ (1+ -(3*σ k))^(m k+1) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) _)
    push_cast
    linarith
  have hu : (1+3*σ k)^(m k+1) * (1+ -(3*σ k))^(m k+1) ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith)
  have hp : 0 ≤ (1+3*σ k)^(m k+1) := by positivity
  exact ⟨hsmall, by linarith [mul_le_mul_of_nonneg_left hl hp]⟩

theorem theta_margin (hk : 8 ≤ k) : (1+σ k)*θ k < 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hc, _⟩ := shape hk
  have ht := θ_pos hk
  have he := η_pos k
  refine lt_of_lt_of_le ?_ hc
  have h := (slack hk).1
  have hs := σ_pos k
  exact mul_lt_mul_of_pos_right (show 1 + σ k < 1 + η k by linarith) ht |>.trans_le
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ht.le (C_large hk).le) (by positivity))

theorem margins (hk : 8 ≤ k) (w : Fin (m k) → ℚ) (hw : ∀ i, 0 < w i) :
    Margins (baseData hk) w (σ k) := by
  have hf := fibre_small hk
  have hs := σ_pos k
  have hu := (slack hk).2
  refine ⟨hs, hw, ?_, (shape hk).1.le, ?_, ?_⟩
  · change v0 k ≤ w0 k
    unfold v0
    exact mul_le_of_le_one_left (w_pos hk).le (by linarith)
  · change (1+3*σ k)^(m k+1) * (K k : ℚ) * (w0 k / v0 k) * θ k ^ m k < 1
    rw [mul_assoc _ _ (w0 k / v0 k), mul_assoc, volume_quarter hk]
    linarith
  · change (1+3*σ k)^m k * (K k : ℚ) * θ k ^ m k < 1
    rw [mul_assoc]
    have h := (pow_le_pow_right₀ (show 1 ≤ 1+3*σ k by linarith) (Nat.le_succ (m k))).trans_lt hu
    linarith [mul_le_mul_of_nonneg_left hf.le (show 0 ≤ (1+3*σ k)^m k by positivity)]

/-- The displacement and divisibility exponents add up to this parameter. -/
noncomputable abbrev parameters (hk : 8 ≤ k) : Parameters (2 + (εStar k : ℝ)) := by
  -- Projections keep the five data fields definitionally transparent.
  have h := shape hk
  have ha := h.2.1
  have hb := h.2.2.1
  have hB := h.2.2.2.1
  have products := h.2.2.2.2.2.2.2
  have hbc := products.1
  have hcb := products.2.1
  have hcθ := products.2.2.1
  have hg := products.2.2.2
  have ht := θ_pos hk
  have hA := A_pos hk
  have hbp := B_pos hk
  have hc := C_large hk
  have hcp := zero_lt_one.trans hc
  have he := η_pos k
  have hgap : 0 < (2+εStar k)*(A k*(1-η k)-θ k) - (1-θ k) :=
    lt_trans (by positivity [t_pos k]) hg
  have hν : 0 < 2+εStar k := by unfold εStar; positivity [t_pos k]
  have h1 : 1 - θ k < (2+εStar k)*(A k - θ k) := by
    linarith only [hgap, mul_pos hν (mul_pos hA he)]
  have h2 : B k < 1/C k := (lt_div_iff₀ hcp).mpr (by
    linarith only [hcb, mul_pos he (mul_pos hcp hbp)])
  have h3 : B k < C k * θ k := by linarith only [hbc, mul_pos he hbp]
  have h4 : C k * θ k < 1 := by linarith only [hcθ, mul_pos he (mul_pos hcp ht)]
  have h5 : η k < 1 := by linarith [small_eta hk]
  exact ⟨θ k, A k, B k, C k, η k, by exact_mod_cast ht, by exact_mod_cast ha,
    by exact_mod_cast hb, by exact_mod_cast hB, by exact_mod_cast h1, by exact_mod_cast hc,
    by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast he,
    by exact_mod_cast h5, by exact_mod_cast hgap⟩

theorem parameter_budget (hk : 8 ≤ k) :
    (η k : ℝ) ≤ LemniscateParameterMargin.budget (parameters hk) := by
  unfold LemniscateParameterMargin.budget LemniscateParameterMargin.gap
  rw [le_div_iff₀ (by norm_num), le_min_iff]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hg⟩ := shape hk
  have h : η k * 4 ≤ G k := by unfold η; linarith
  unfold G x at h
  refine ⟨by exact_mod_cast (show η k * 4 ≤ 1 by linarith [small_eta hk]), ?_⟩
  change (η k : ℝ) * 4 ≤ (2 + (εStar k : ℝ)) *
    ((A k : ℝ) * (1 - (η k : ℝ)) - (θ k : ℝ)) - (1 - (θ k : ℝ))
  exact_mod_cast h

theorem label_margin (hk : 8 ≤ k) :
    ((m k : ℚ)+1) * (v0 k / w0 k) * (A k / θ k) ^ m k < η k := by
  have hw := w_pos hk
  have ht := θ_pos hk
  have ha := A_pos hk
  have h := (shape hk).2.2.1
  have hc := (weight_bounds hk).2.2.2.1
  rw [w0, div_inv_eq_mul] at hc
  calc
    _ = 4 * ((m k : ℚ)+1) * ((K k : ℚ) * A k ^ m k) := by
      rw [v0, div_pow]
      field_simp
    _ ≤ 4 * ((m k : ℚ)+1) * ((K k : ℚ) * B k ^ m k) := by gcongr
    _ ≤ 4 * ((m k : ℚ)+1) * (1 / Z k) := by gcongr
    _ ≤ (12 * (m k : ℚ)+1001) / Z k := by
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℚ) (m k)]) (Z_pos k).le
    _ < _ := small_cost hk

theorem initial_margin (hk : 8 ≤ k) :
    (Arithmetic.lcmConstant / (θ k : ℝ) * m k + Real.log 2) / (v0 k : ℝ) +
      1000 * (K k : ℝ) / (w0 k : ℝ) < (η k : ℝ) := by
  have ht : (1/2 : ℝ) < θ k := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (shape hk).1
    push_cast at h
    exact h
  have hz : (0 : ℝ) < Z k := by exact_mod_cast Z_pos k
  have hv : (Z k : ℝ) ≤ v0 k := by exact_mod_cast (weight_bounds hk).2.2.1
  have hw : (K k : ℝ) / (w0 k : ℝ) ≤ 1 / (Z k : ℝ) := by
    exact_mod_cast (weight_bounds hk).2.2.2.1
  have hl : Arithmetic.lcmConstant / (θ k : ℝ) ≤ 12 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith [LemniscateDyadic.SiegelLandau.lcm_bound])
  have hn : Arithmetic.lcmConstant / (θ k : ℝ) * m k + Real.log 2 ≤ 12 * (m k : ℝ) + 1 :=
    add_le_add (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (by linarith [Real.log_two_lt_d9])
  rw [mul_div_assoc 1000]
  calc
    _ ≤ (12 * (m k : ℝ) + 1) / (Z k : ℝ) + 1000 * (1 / (Z k : ℝ)) :=
      add_le_add ((div_le_div_of_nonneg_right hn (hz.trans_le hv).le).trans
        (div_le_div_of_nonneg_left (by positivity) hz hv)) (mul_le_mul_of_nonneg_left hw (by norm_num))
    _ = (12 * (m k : ℝ) + 1001) / (Z k : ℝ) := by ring
    _ < _ := by exact_mod_cast small_cost hk

private theorem collision_lower (hk : 8 ≤ k) :
    24 < η k ^ 2 * (B k / A k) ^ m k / (4 * ((m k : ℚ)+1)) := by
  obtain ⟨_, _, _, _, _, _, ha, _⟩ := shape hk
  have hr : Z k ≤ (B k / A k) ^ m k :=
    pow_le_pow_left₀ (by positivity [η_pos k]) ((le_div_iff₀ (A_pos hk)).mpr ha) _
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [dimension_scaled hk, mul_le_mul_of_nonneg_left hr (sq_nonneg (η k)),
    Nat.cast_nonneg (α := ℚ) (m k)]

theorem collision_ratio (hk : 8 ≤ k) :
    16 < t k ^ 4 * (B k / A k) ^ m k / (4 * ((m k : ℚ)+1)) := by
  have h := collision_lower hk
  rw [η, ← pow_mul] at h
  exact lt_trans (by norm_num) h

theorem collision_margin (hk : 8 ≤ k) :
    3 < collisionConstant * ((η k : ℝ)^2 * (K k : ℝ) * (θ k : ℝ) ^ m k /
      (((m k : ℝ) + 1) * (v0 k : ℝ) * (A k : ℝ) ^ m k)) := by
  have heq : η k ^ 2 * (K k : ℚ) * θ k ^ m k /
      (((m k : ℚ)+1) * v0 k * A k ^ m k) =
      η k ^ 2 * (B k / A k) ^ m k / (4 * ((m k : ℚ)+1)) := by
    have hK : (0 : ℚ) < K k := by exact_mod_cast (grid_bounds hk).1
    have ht := θ_pos hk
    have hb := B_pos hk
    have ha := A_pos hk
    rw [v0, w0, div_pow]
    field_simp
  have h := (collision_lower hk).trans_eq heq.symm
  have hc : (1/8 : ℝ) < collisionConstant := by
    unfold collisionConstant
    linarith [Real.log_two_gt_d9]
  rw [show (3 : ℝ) = 1/8 * 24 by norm_num]
  exact mul_lt_mul'' hc (by exact_mod_cast h) (by norm_num) (by norm_num)

noncomputable abbrev scalarData (hk : 8 ≤ k) : ScalarData (2 + (εStar k : ℝ)) 1000 :=
  ⟨baseData hk, g k, rfl, parameters hk, rfl,
    (initial_margin hk).trans_le (parameter_budget hk), collision_margin hk⟩

theorem scalar_certificate (hk : 8 ≤ k) :
    let s := scalarData hk
    ((s.B.m : ℝ)+1) * (s.B.v0 : ℝ) / (s.B.w0 : ℝ) *
      ((s.P.A : ℝ) / (s.B.theta : ℝ)) ^ s.B.m < s.P.eta ∧
    (Arithmetic.lcmConstant / (s.B.theta : ℝ) * s.B.m + Real.log 2) / (s.B.v0 : ℝ) +
      1000 * (s.B.K : ℝ) / (s.B.w0 : ℝ) < LemniscateParameterMargin.budget s.P ∧
    3 < collisionConstant * (s.P.eta ^ 2 * (s.B.K : ℝ) * (s.B.theta : ℝ)^s.B.m /
      (((s.B.m : ℝ) + 1) * (s.B.v0 : ℝ) * (s.P.A : ℝ)^s.B.m)) := by
  refine ⟨?_, (scalarData hk).initial_margin, (scalarData hk).collision_margin⟩
  rw [mul_div_assoc]
  change ((m k : ℝ)+1) * ((v0 k : ℝ) / (w0 k : ℝ)) *
    ((A k : ℝ) / (θ k : ℝ)) ^ m k < (η k : ℝ)
  exact_mod_cast label_margin hk

/-! The derivative scale has no factor w₀/v₀. -/

private theorem inverse_scales (hk : 8 ≤ k) :
    (σ k)⁻¹ ≤ (T k : ℚ)^7 ∧ (eStar (σ k))⁻¹ ≤ (T k : ℚ)^7 := by
  have ht : (256 : ℚ) ≤ T k := by exact_mod_cast T_lower hk
  have hp : (0 : ℚ) < T k := by linarith
  have hm : (m k : ℚ) + 3 ≤ (T k : ℚ)^4 := by exact_mod_cast (dimension_bounds hk).2
  have hs := σ_pos k
  have he : σ k ≤ 1 := by linarith [(slack hk).1, small_eta hk]
  have hi : (σ k)⁻¹ ≤ 16 * (T k : ℚ)^6 := by
    calc
      _ = 16 * ((m k : ℚ)+1) * (T k : ℚ)^2 := by
        unfold σ t
        field_simp
      _ ≤ 16 * (T k : ℚ)^4 * (T k : ℚ)^2 := by gcongr; linarith
      _ = _ := by ring
  have h7 : 64 * (T k : ℚ)^6 ≤ (T k : ℚ)^7 := by
    rw [pow_succ (T k : ℚ) 6, mul_comm 64]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨by linarith [pow_nonneg hp.le 6], ?_⟩
  rw [eStar, inv_div, div_eq_mul_inv]
  exact (mul_le_mul (show 2*(1+σ k) ≤ 4 by linarith) hi (by positivity) (by norm_num)).trans
    (by linarith)

/-- One estimate works for both comparison constants, at n = m and n = m+1. -/
private theorem separation_bound (hk : 8 ≤ k) {n : ℕ} (hn : n ≤ m k+1)
    {s : ℚ} (hs : 0 < s) (hi : s⁻¹ ≤ (T k : ℚ)^7) :
    separationConstant n s ≤ 2 * (T k : ℚ)^(16*(m k+3)) := by
  have ht : (256 : ℚ) ≤ T k := by exact_mod_cast T_lower hk
  have hp : (1 : ℚ) ≤ T k := by linarith
  have hp' : (0 : ℚ) < T k := by linarith
  have h4 : (n : ℚ)+2 ≤ (T k : ℚ)^4 := by
    have := (dimension_bounds hk).2
    exact_mod_cast (show n+2 ≤ T k ^ 4 by omega)
  have h11 : ((n : ℚ)+2) / s ≤ (T k : ℚ)^11 := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul h4 hi (by positivity) (by positivity)).trans_eq (by ring)
  have h12 : 1 + ((n : ℚ)+2) / s ≤ (T k : ℚ)^12 := by
    rw [pow_succ]
    nlinarith [one_le_pow₀ hp (n := 11)]
  unfold separationConstant
  rw [mul_assoc, ← mul_pow]
  have h16 : ((n : ℚ)+2) * (1 + ((n : ℚ)+2) / s) ≤ (T k : ℚ)^16 :=
    (mul_le_mul h4 h12 (by positivity) (by positivity)).trans_eq (by ring)
  rw [pow_mul]
  have h1 := one_le_pow₀ hp (n := 16)
  have hn' : n + 2 ≤ m k + 3 := by omega
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) h16 _).trans
    (pow_le_pow_right₀ h1 hn')) (by norm_num)

private theorem M_bound (hk : 8 ≤ k) :
    M (m k) (σ k) ≤ 2^(m k+6) * (T k : ℚ)^(16*(m k+3)) := by
  obtain ⟨hσ, he⟩ := inverse_scales hk
  have hs := σ_pos k
  have h1 := separation_bound hk (Nat.le_succ _) hs hσ
  have h2 := separation_bound hk le_rfl (show 0 < eStar (σ k) by unfold eStar; positivity) he
  let Y := (T k : ℚ)^(16*(m k+3))
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hpow : (1 : ℚ) ≤ 2^(m k+3) := one_le_pow₀ (by norm_num)
  unfold M
  calc
    _ ≤ 2 * Y + 3 * 2^(m k+3) * (2 * Y) :=
      add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ ≤ 2^(m k+6) * Y := by
      rw [show m k+6 = (m k+3)+3 by omega, pow_add (2 : ℚ) (m k+3) 3]
      linarith only [mul_le_mul_of_nonneg_right hpow hy]

theorem gap_factor (hk : 8 ≤ k) :
    M (m k) (σ k) * 2^(m k+1) * w0 k < (D k : ℚ) := by
  have hw := w_pos hk
  have hu := (weight_bounds hk).2.1
  have h := M_bound hk
  calc
    _ ≤ 2^(m k+6) * (T k : ℚ)^(16*(m k+3)) * 2^(m k+1) * 2^m k := by gcongr
    _ = (2 : ℚ)^(3*m k+7+16*k*(m k+3)) := by
      unfold T
      push_cast
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      ring
    _ < (D k : ℚ) := by
      unfold D
      push_cast
      exact pow_lt_pow_right₀ (by norm_num) (exponent_slack hk)

/-- Adjacent written weights, indexed from zero here. No positivity input is needed. -/
def Adjacent (hk : 8 ≤ k) (w : Fin (m k) → ℚ) : Prop :=
  (D k : ℚ) < w ⟨0, (baseData hk).m_pos⟩ ∧
  ∀ j i : Fin (m k), j.val + 1 = i.val → (D k : ℚ) * w j < w i

theorem above_D (hk : 8 ≤ k) {w : Fin (m k) → ℚ} (hw : Adjacent hk w) :
    ∀ i, (D k : ℚ) < w i := by
  have hD : (1 : ℚ) ≤ D k := by unfold D; push_cast; exact one_le_pow₀ (by norm_num)
  rintro ⟨i, hi⟩
  induction i with
  | zero => exact hw.1
  | succ i ih =>
    have h := ih (by omega)
    exact (h.trans_le (le_mul_of_one_le_left (by linarith) hD)).trans (hw.2 _ _ rfl)

/-- The first ratio starts at w₀, and the exchange loss uses the intrinsic m+1. -/
theorem gaps (hk : 8 ≤ k) {w : Fin (m k) → ℚ} (hw : Adjacent hk w) :
    Gaps (baseData hk) w (σ k) := by
  let b := baseData hk
  let ρ := degreeWeights b w
  let L := M (m k) (σ k) * 2^(m k+1)
  have hp : ∀ i, 0 < w i := fun i => (Nat.cast_nonneg _).trans_lt (above_D hk hw i)
  have hM : 1 ≤ M (m k) (σ k) := by
    have h := margins hk w hp
    have h1 := LemniscateComparisonConstant.one_le_constant h.charged _ h.pos
    rw [h.comparison] at h1
    exact_mod_cast h1
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ (by norm_num))
  have hD : L < (D k : ℚ) :=
    (le_mul_of_one_le_right (zero_le_one.trans hL) (weight_bounds hk).1.le).trans_lt (gap_factor hk)
  have step (j i : Fin (m k+1)) (h : j.val+1 = i.val) : L * ρ j < ρ i := by
    cases i using Fin.cases with
    | zero => simp at h
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (gap_factor hk).trans (above_D hk hw i)
      | succ j =>
        exact (mul_lt_mul_of_pos_right hD (hp j)).trans (hw.2 j i (by simpa using h))
  have mono : StrictMono ρ := Fin.strictMono_iff_lt_succ.mpr fun j =>
    (le_mul_of_one_le_left (degreeWeights_pos b w hp j.castSucc).le hL).trans_lt (step _ _ rfl)
  intro j i h
  let l : Fin (b.m+1) := ⟨j.val+1, lt_of_le_of_lt h i.isLt⟩
  exact (step j l rfl).trans_le (mono.monotone (Fin.mk_le_mk.mpr h))

end QuadraticPi.OmegaBase2.Schedule
