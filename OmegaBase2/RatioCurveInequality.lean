import OmegaBase2.ExchangeLemma
import QuadraticPi.LemniscateCurveExcess
import OAI.NumberTheory.PiExponent.Geometry.CurveInequalityIntrinsic

/-!
# Two weights for the lemniscate curve inequality

The auxiliary and contacts use the original jets. Only derivative costs,
persistence and the associated rectangles use the enlarged zeroth cost.
All OAI declarations come from the frozen cubic distribution.
-/
set_option autoImplicit false

noncomputable section
namespace QuadraticPi.OmegaBase2

open OAI.PiExponent OAI.PiExponent.DerivativeIdeals
open SeparatedWeightPA PAWeightGeometry LemniscateInterpolation
open LemniscateGeometryFrame LemniscateCompactification.Elliptic
open LemniscateNormalComparison LemniscatePrimeUpper LemniscatePrimeGeometry
open LemniscateContactFamily CurveValuationCenter PlaceValuationRing
open Filter Topology

/-- Original scalar margins. No product separation is included. -/
structure Margins (B : BaseData) (w : Fin B.m → ℚ) (σ : ℚ) : Prop where
  pos : 0 < σ
  weights : ∀ i, 0 < w i
  zeroth : B.v0 ≤ B.w0
  half : 1/2 ≤ B.theta
  volume : (1+3*σ)^(B.m+1) * B.K * (B.w0/B.v0) * B.theta^B.m < 1
  fibre : (1+3*σ)^B.m * B.K * B.theta^B.m < 1

def eStar (σ : ℚ) : ℚ := σ / (2*(1+σ))

def M (m : ℕ) (σ : ℚ) : ℚ :=
  separationConstant m σ + 3 * 2^(m+3) * separationConstant (m+1) (eStar σ)

def Gaps (B : BaseData) (w : Fin B.m → ℚ) (σ : ℚ) : Prop :=
  ∀ j i : Fin (B.m+1), j < i →
    M B.m σ * 2^(B.m+1) * degreeWeights B w j < degreeWeights B w i

variable {B : BaseData} {w : Fin B.m → ℚ} {σ : ℚ}

/-- The inflated fibre margin pays both uninflated volumes after v₀ becomes w₀. -/
abbrev Margins.charged (D : Margins B w σ) : BaseData :=
  have h : (B.K : ℚ) * B.theta^B.m < 1 := by
    have ht := B.theta_pos
    have hσ := D.pos
    apply lt_of_le_of_lt _ D.fibre
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  { B with
    v0 := B.w0
    v0_pos := B.w0_pos
    fiber_volume := h
    total_volume := by simpa only [div_self B.w0_pos.ne', mul_one] using h }

theorem Margins.budget (D : Margins B w σ) :
    LemniscateGrowthBudget.epsilon σ D.charged.w0 D.charged.v0 = eStar σ := by
  have hw := B.w0_pos
  have hs := D.pos
  change min σ (σ*B.w0 / (2*(1+σ)*B.w0)) = σ / (2*(1+σ))
  rw [mul_div_mul_right _ _ hw.ne', min_eq_right]
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)

theorem Margins.comparison (D : Margins B w σ) :
    LemniscateComparisonConstant.constant D.charged σ = M B.m σ := by
  unfold LemniscateComparisonConstant.constant
  rw [D.budget]
  rfl

theorem Margins.bounds (D : Margins B w σ) (i : Fin (B.m+1)) :
    jetWeights B w i ≤ jetWeights D.charged w i ∧
    jetWeights D.charged w i ≤ 2 * degreeWeights B w i := by
  cases i using Fin.cases with
  | zero =>
    change B.v0 ≤ B.w0 ∧ B.w0 ≤ 2*B.w0
    exact ⟨D.zeroth, by linarith [B.w0_pos]⟩
  | succ j =>
    refine ⟨le_rfl, (div_le_iff₀ B.theta_pos).mpr ?_⟩
    change w j ≤ 2*w j*B.theta
    nlinarith [D.half, D.weights j]

theorem Margins.word_le (D : Margins B w σ) (I : List (Fin (B.m+1))) :
    (I.map (jetWeights B w)).sum ≤ (I.map (jetWeights D.charged w)).sum := by
  induction I with
  | nil => exact le_rfl
  | cons i t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (D.bounds i).1 ih

theorem Margins.ratio (D : Margins B w σ) (gap : Gaps B w σ) :
    PiExchange.Ratio (fun i => (degreeWeights B w i : ℝ)) (jetCosts D.charged w)
      (LemniscateComparisonConstant.constant D.charged σ : ℝ) 2 where
  oneM := LemniscateComparisonConstant.one_le_constant D.charged σ D.pos
  oneR := by norm_num
  pos i := by exact_mod_cast degreeWeights_pos B w D.weights i
  bound i := by
    unfold jetCosts
    exact ⟨by exact_mod_cast jetWeights_pos D.charged w D.weights i,
      by exact_mod_cast (D.bounds i).2⟩
  gap j i h := by
    rw [D.comparison]
    exact_mod_cast gap j i h

variable {E : Type*} [Field E] [Algebra ℂ E]
variable (hres : ∀ p : NormalizedPlace ℂ E,
    Algebra.IsIntegral ℂ (IsLocalRing.ResidueField (ring p)))
  (hfinite : ∀ f : E, Transcendental ℂ f →
    FiniteDimensional (IntermediateField.adjoin ℂ {f}) E)
  (D : Margins B w σ)
  (z : Fin (B.m+2) → E) (c : Fin B.K → Fin B.m → ℂ)
  (hz : ∃ i, Transcendental ℂ (z i))
  (hcurve : z 0^3-z 0 = z (0 : Fin (B.m+1)).succ^2)
  (hexcess : CurveContactSum.weightedDegree hfinite z (sourceWeights B w) <
    (1+(σ : ℝ)) * ∑ p ∈ places hfinite z c hz,
      (contact hres hfinite z c hz hcurve (jetWeights B w) p : ℝ))

include hexcess in
/-- The witness is normal in y and nonzero modulo the cubic. Its jets and the
contact numbers still use V. The same N works for every charged rectangle. -/
theorem original_contacts_vanish :
    ∃ N : ℕ, 0 < N ∧ 6*B.w0 ≤ (N : ℚ) ∧ UniformRectangles D.charged w σ N ∧
      ∃ F : LemniscateInterpolation.WeightedPolynomials B w N,
        F.val ∉ relationIdeal B.m ∧
        (∀ j, LemniscateInterpolation.formalJet (c j) F.val ∈
          JetGeometry.rationalWeightedIdeal (jetWeights B w)
          (fun i => (jetWeights_pos B w D.weights i).le) ((1+3*σ)*N)) ∧
        ∀ I : List (Fin (B.m+1)), (I.map (jetWeights D.charged w)).sum ≤ eStar σ*N →
          MvPolynomial.aeval z (polynomialFrameWord B.m I F.val) = 0 := by
  have hv := jetWeights_pos B w D.weights
  have hs := D.pos
  have haux := LemniscateAuxiliaryPolynomial.eventually_exists_nonzero_elliptic_auxiliary
    B w D.weights (jetWeights B w) hv (a := 1+3*σ) (by positivity) (by
      have hp := product_ratio B w D.weights
      unfold degreeWeights at hp
      rw [mul_div_assoc, hp]
      have h := (show (((1+3*σ)^(B.m+1) * B.K * (B.w0/B.v0) * B.theta^B.m : ℚ) : ℝ) < 1
        by exact_mod_cast D.volume)
      push_cast at h ⊢
      convert h using 1
      ring) c
  have hrect := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_uniformRectangles D.charged w D.weights σ hs)
  have hlarge : ∀ᶠ N : ℕ in atTop, 6*B.w0 ≤ (N : ℚ) :=
    (tendsto_natCast_atTop_atTop (R := ℚ)).eventually (eventually_ge_atTop _)
  obtain ⟨N, ⟨F, _, hFrel, _, hjet⟩, hrectN, hlargeN, hN⟩ :=
    (haux.and (hrect.and (hlarge.and (eventually_gt_atTop (0 : ℕ))))).exists
  refine ⟨N, hN, hlargeN, hrectN, F, hFrel, hjet, ?_⟩
  rw [← D.budget]
  refine LemniscateCurveDerivativeVanishing.words_vanish_of_local_orders hfinite
    D.charged w D.weights z σ hs N hN F.val (fun e he => (F.property e he).2)
    (places hfinite z c hz) (contact hres hfinite z c hz hcurve (jetWeights B w))
    (fun p _ => contact_nonneg hres hfinite z c hz hcurve _ hv p) ?_ hexcess
  intro I hne p hp
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (D.word_le I) _)
    (contact_nonneg hres hfinite z c hz hcurve _ hv p)).trans
      (frameWord_order_lower hres hfinite z c hz hcurve _ hv _ F.val hjet I hne p hp)

include D hexcess in
/-- Excess forces the elliptic coordinates to vanish. The prime, the comparison
and the exclusion below are constructed from the curve and the same witness. -/
theorem persistent_projection (gap : Gaps B w σ)
    (hgen : IntermediateField.adjoin ℂ (Set.range z) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) :
    z 0 = 0 ∧ z (0 : Fin (B.m+1)).succ = 0 := by
  classical
  obtain ⟨N, hN, hlarge, hrect, F, hFrel, _, hwords⟩ :=
    original_contacts_vanish hres hfinite D z c hz hcurve hexcess
  have hS : (places hfinite z c hz).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, mul_zero] at hexcess
    exact not_lt_of_ge (CurveContactSum.weightedDegree_nonneg hfinite z _) hexcess
  obtain ⟨p, hp⟩ := hS
  let := hres p
  let a := c (center hfinite z c hz p hp)
  let P := RingHom.ker (MvPolynomial.aeval (R := ℂ) z).toRingHom
  have hP : P.IsPrime := RingHom.ker_isPrime _
  have hcubic : relationIdeal B.m ≤ P := by
    apply Ideal.span_le.mpr
    rintro g (rfl : g = relation B.m)
    change MvPolynomial.aeval z (relation B.m) = 0
    simp only [relation, map_add, map_sub, map_pow, MvPolynomial.aeval_X]
    linear_combination -hcurve
  have hcenter : ∀ f ∈ P, MvPolynomial.eval (Fin.cases 0 (Fin.cases 0 a)) f = 0 :=
    fun f hf => LemniscateCenteredKernel.eval_eq_zero_of_aeval_eq_zero p z _
      (centered hfinite z c hz p hp) f hf
  have hJvalue : MvPolynomial.eval (Fin.cases 0 (Fin.cases 0 a))
      (jacobianPolynomial B.m) = -1 := by simp [jacobianPolynomial]
  have hJP : jacobianPolynomial B.m ∉ P := by
    intro h
    exact (neg_ne_zero.mpr one_ne_zero) (hJvalue.symm.trans (hcenter _ h))

  let δ := rectangleScale D.charged σ * ((N : ℚ) : ℝ)
  have hδ : 0 ≤ δ := (mul_pos (rectangleScale_pos D.charged σ D.pos)
    (by exact_mod_cast hN)).le
  have hbudget : ((B.m : ℝ)+3)*δ =
      ((LemniscateGrowthBudget.epsilon σ D.charged.w0 D.charged.v0*N : ℚ) : ℝ) := by
    have hd : (B.m : ℝ)+3 ≠ 0 := by positivity
    simp only [δ, rectangleScale, Rat.cast_mul]
    change ((B.m : ℝ)+3) * (_ / ((B.m : ℝ)+3) * _) = _
    field_simp
  have hr := D.ratio gap
  have hvanish : ∀ I : List (Fin (B.m+1)), wordCost (jetCosts D.charged w) I ≤
      ((B.m : ℝ)+3)*δ → wordDerivative (polynomialFrame B.m) I F.val ∈ P := by
    intro I hI
    change MvPolynomial.aeval z (polynomialFrameWord B.m I F.val) = 0
    apply hwords I
    rw [hbudget, D.budget, ← wordCost_cast D.charged w I] at hI
    exact_mod_cast hI
  obtain ⟨r, hrlt, Q, hQr, _, hQP, hstrict, _, _, hpersist⟩ :=
    LemniscatePersistentIdeals.exists_persistent_elliptic_component (m := B.m)
      (jetCosts D.charged w) (fun i => (hr.bound i).1.le) δ hδ F.val hFrel P hP hcubic
      (CurvePrimeHeight.kernel_height_succ_le z hgen htrdeg) hvanish
  let : Q.IsPrime := hQr.isPrime
  have hJQ : jacobianPolynomial B.m ∉ Q := fun h => hJP (hQP h)
  have hJ := primeJacobian_ne_zero Q hJQ
  -- Both prime-local length bounds are on the ideal at rδ, localized at this Q.
  have hcmp := normal_product_comparison D.charged w D.weights σ (N : ℚ) D.pos hlarge
    (by simpa only [Rat.cast_natCast] using hrect) ((r : ℝ)*δ)
    ((mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ (B.m : ℝ)+3 by
      exact_mod_cast Nat.le_of_lt hrlt) hδ).trans_eq hbudget)
    F.val (fun e he => (F.property e he).2) Q hQr hJ hpersist
  have hagree : ∀ i, i ≠ 0 → frameNormal Q hJ i = coordinateNormal Q i := by
    intro i hi
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ j => rw [frameNormal, coordinateNormal, NormalBasisRigidity.frameBasis_succ]
  obtain ⟨b, d, hb, hd⟩ := constant_projection_of_exclusion Q hstrict hJ
    (fun A C hA hC i _ ia ic high =>
      PiExchange.frameExchange (K := Q.ResidueField) (coordinateNormal Q) (frameNormal Q hJ)
        hagree hr hcmp A C hA hC i ia ic high)
  have hconst : ∃ b d : ℂ, MvPolynomial.X (0 : Fin (B.m+2)) - MvPolynomial.C b ∈ P ∧
      MvPolynomial.X (0 : Fin (B.m+1)).succ - MvPolynomial.C d ∈ P := by
    refine ⟨b, d, hQP ?_, hQP ?_⟩
    · apply Ideal.algebraMap_residueField_eq_zero.mp
      change primeResidueMap Q (MvPolynomial.X 0 - MvPolynomial.C b) = 0
      rw [map_sub, show primeResidueMap Q (MvPolynomial.C b) =
        algebraMap ℂ Q.ResidueField b from (primeResidueMap Q).commutes b]
      exact sub_eq_zero.mpr hb.symm
    · apply Ideal.algebraMap_residueField_eq_zero.mp
      change primeResidueMap Q (MvPolynomial.X (0 : Fin (B.m+1)).succ - MvPolynomial.C d) = 0
      rw [map_sub, show primeResidueMap Q (MvPolynomial.C d) =
        algebraMap ℂ Q.ResidueField d from (primeResidueMap Q).commutes d]
      exact sub_eq_zero.mpr hd.symm
  simpa only [P, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.aeval_X] using
      LemniscatePersistentProjection.projection_eq_zero_of_center P a hcenter hconst

/- On the logarithmic fibre the leading coordinate is already 1. It suffices
to port the ordinary branch of the ratio proof. The constant drops to P(m,σ)
and the original costs return, including at index zero. -/
theorem Margins.original_ratio (D : Margins B w σ) (gap : Gaps B w σ) :
    PiExchange.Ratio (fun i => (degreeWeights B w i : ℝ)) (jetCosts B w)
      (PersistentWeightComparison.comparisonConstant B.m σ) 2 := by
  have r := D.ratio gap
  have hs : (0 : ℝ) < σ := by exact_mod_cast D.pos
  have hle : PersistentWeightComparison.comparisonConstant B.m σ ≤
      (LemniscateComparisonConstant.constant D.charged σ : ℝ) := by
    unfold PersistentWeightComparison.comparisonConstant
    rw [← LemniscateComparisonConstant.separationConstant_cast]
    exact_mod_cast LemniscateComparisonConstant.ordinary_le_constant D.charged σ D.pos
  refine ⟨?_, r.oneR, r.pos, ?_, ?_⟩
  · simpa [PersistentWeightComparison.comparisonConstant] using
      NormalBasisProducts.rectangular_factor_le_constant B.m 0 σ hs (Nat.zero_le _)
  · intro i
    unfold jetCosts
    exact ⟨by exact_mod_cast jetWeights_pos B w D.weights i,
      by exact_mod_cast (D.bounds i).1.trans (D.bounds i).2⟩
  · intro j i h
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity))
      (r.pos j).le).trans_lt (r.gap j i h)

private theorem drop_zero {m : ℕ} {ρ v : Fin (m+1) → ℝ} {C : ℝ}
    (r : PiExchange.Ratio ρ v C 2) :
    PiExchange.Ratio (fun i : Fin m => ρ i.succ) (fun i => v i.succ) C 2 := by
  refine ⟨r.oneM, r.oneR, fun i => r.pos i.succ, fun i => r.bound i.succ, ?_⟩
  intro j i h
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ r.oneR (Nat.le_succ m)) (zero_le_one.trans r.oneM))
    (r.pos j.succ).le).trans_lt (r.gap j.succ i.succ (Fin.succ_lt_succ_iff.mpr h))

open CurveFieldRigidity

include D in
/-- Ratio version at (1,X₁,…,Xₘ), using only frozen ordinary comparison results. -/
theorem logarithmic_fibre (gap : Gaps B w σ) (ht : (1+σ)*B.theta < 1)
    (x : Fin B.m → E) (hc : CoordinatewiseDistinct c)
    (hgen : IntermediateField.adjoin ℂ (Set.range (CurveContactFamily.fibre x)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1)
    (hx : ∃ i, Transcendental ℂ (CurveContactFamily.fibre x i)) :
    (1+(σ : ℝ)) * ∑ p ∈ CurveContactFamily.places hfinite (CurveContactFamily.fibre x) c hx,
      (CurveContactFamily.contact hres hfinite (CurveContactFamily.fibre x) c hx
        (jetWeights B w) p : ℝ) ≤
      CurveContactSum.weightedDegree hfinite (CurveContactFamily.fibre x) (degreeWeights B w) := by
  have hw := degreeWeights_pos B w D.weights
  have hv := jetWeights_pos B w D.weights
  have hs := D.pos
  have hsR : (0 : ℝ) < σ := by exact_mod_cast hs
  have htR : (1+(σ : ℝ)) * B.theta < 1 := by exact_mod_cast ht
  have hcoord (i : Fin B.m) :
      (1+(σ : ℝ)) * (degreeWeights B w i.succ : ℝ) < jetWeights B w i.succ := by
    simp only [degreeWeights, jetWeights, Fin.cases_succ, Rat.cast_div]
    apply (lt_div_iff₀ (show (0 : ℝ) < B.theta by exact_mod_cast B.theta_pos)).mpr
    have hi : (0 : ℝ) < w i := by exact_mod_cast D.weights i
    nlinarith [mul_lt_mul_of_pos_right htR hi]
  by_contra! hex
  refine CurveInequality.no_fibre_excess_of_constant_coordinate hres hfinite x c hc hx
    (degreeWeights B w) (jetWeights B w) hw hv σ hs hcoord ?_ hex
  let v := fun i : Fin B.m => jetWeights B w i.succ
  let cost := fun i => (v i : ℝ)
  have hcost (i) : 0 < cost i := by
    change (0 : ℝ) < jetWeights B w i.succ
    exact_mod_cast hv i.succ
  have hvol : (B.K : ℝ) * (1+3*(σ : ℝ))^B.m *
      (∏ i : Fin B.m, (degreeWeights B w i.succ : ℝ)) /
      (∏ i : Fin B.m, (jetWeights B w i.succ : ℝ)) < 1 := by
    rw [mul_div_assoc, fibre_product_ratio B w D.weights, mul_comm (B.K : ℝ)]
    exact_mod_cast D.fibre
  have haux := OrdinaryAuxiliaryJet.eventually_exists_auxiliaryPolynomial_nat
    (fun i => degreeWeights B w i.succ) v (fun i => hw i.succ) (fun i => hv i.succ)
    B.K (a := 1+3*σ) (by positivity) (by simpa [v] using hvol) c
  have hrect := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (PersistentWeightComparison.eventually_uniformRectangles B.m cost hcost
      ((σ : ℝ)/((B.m : ℝ)+2)) (by positivity))
  obtain ⟨N, ⟨F, hF0, hF, hjet⟩, hrectN, hN⟩ :=
    (haux.and (hrect.and (eventually_gt_atTop (0 : ℕ)))).exists
  have hdeg : CurveContactSum.weightedDegree hfinite (CurveContactFamily.fibre x)
      (degreeWeights B w) =
      CurveContactSum.weightedDegree hfinite x (fun i => degreeWeights B w i.succ) :=
    FibreContact.weightedDegree_one hfinite (degreeWeights B w) x
  rw [hdeg] at hex
  have hwords := CurveDerivativeVanishing.ordinary_words_vanish hres hfinite x c hx
    (degreeWeights B w) (jetWeights B w) hw hv σ hs N hN F hF hjet hex
  let P := coordinateKernel x
  have hheight : P.height ≤ B.m :=
    CurvePrimeHeight.kernel_height_le x (CurveFieldRigidity.fibre_generates x hgen) htrdeg
  let δ := (σ : ℝ)/((B.m : ℝ)+2)*N
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hbudget : ((B.m : ℝ)+2)*δ = (σ : ℝ)*N := by
    have hd : (B.m : ℝ)+2 ≠ 0 := by positivity
    unfold δ
    field_simp
  obtain ⟨r, _, Q, hQr, _, hQP, _, _, hpersist⟩ :=
    OrdinaryDerivatives.exists_persistent_component cost (fun i => (hcost i).le)
      δ hδ F hF0 B.m P inferInstance hheight
      (fun I hI => hwords I (by rwa [hbudget] at hI))
  let : Q.IsPrime := hQr.isPrime
  let : Algebra.EssFiniteType ℂ Q.ResidueField :=
    Algebra.EssFiniteType.comp ℂ (OrdinaryDerivatives.Polynomial B.m) Q.ResidueField
  have hFQ : F ∈ Q := hQr.le
    (self_mem_derivativeIdeal (OrdinaryDerivatives.partialFrame B.m) cost ((r : ℝ)*δ) F
      (mul_nonneg (Nat.cast_nonneg r) hδ))
  have hQ0 : Q ≠ ⊥ := fun h => hF0 (by simpa only [h, Ideal.mem_bot] using hFQ)
  have hcmp := PersistentWeightComparison.ordinary_normal_comparison (m := B.m)
    (n := B.m) (by omega) (fun i => degreeWeights B w i.succ) (fun i => hw i.succ)
    cost hcost σ N hsR (by exact_mod_cast hN) hrectN F hF _ Q hQr hpersist
  obtain ⟨i, a, ha⟩ := coordinate_constant_of_generic_normal_separation
    (primeResidueMap Q) Q (fun _ => Ideal.algebraMap_residueField_eq_zero) hQ0
    (PiExchange.ordinaryExchange (K := Q.ResidueField)
      (genericCoordinateNormals (primeResidueMap Q) Q) (drop_zero (D.original_ratio gap)) hcmp)
  refine ⟨i, a, ?_⟩
  simpa only [P, mem_coordinateKernel, map_sub, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, sub_eq_zero] using hQP ha

variable [Algebra.EssFiniteType ℂ E]

include D in
/-- The cubic weighted curve inequality with ratio gaps and original contacts. -/
theorem weighted_curve_inequality (gap : Gaps B w σ) (ht : (1+σ)*B.theta < 1)
    (hc : CoordinatewiseDistinct c) (hgen : IntermediateField.adjoin ℂ (Set.range z) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) :
    let hres := PlaceLocalRing.residue_integral htrdeg.le
    let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg
    let hz := CurveInequality.nonconstant_coordinates z hgen htrdeg
    (1+(σ : ℝ)) * ∑ p ∈ places hfinite z c hz,
      (contact hres hfinite z c hz hcurve (jetWeights B w) p : ℝ) ≤
        CurveContactSum.weightedDegree hfinite z (sourceWeights B w) := by
  dsimp only
  let hres := PlaceLocalRing.residue_integral htrdeg.le
  let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg
  have hz := CurveInequality.nonconstant_coordinates z hgen htrdeg
  by_contra h
  have hexcess := lt_of_not_ge h
  obtain ⟨hx0, hy0⟩ :=
    persistent_projection hres hfinite D z c hz hcurve hexcess gap hgen htrdeg
  let x : Fin B.m → E := fun i => z i.succ.succ
  have hzf : z = LemniscatePlaceContact.fibre x := by
    funext i
    cases i using Fin.cases with
    | zero => exact hx0
    | succ i =>
      cases i using Fin.cases with
      | zero => exact hy0
      | succ i => rfl
  have hgenf : IntermediateField.adjoin ℂ (Set.range (LemniscatePlaceContact.fibre x)) = ⊤ := by
    rwa [hzf] at hgen
  have hgenlog := LemniscateCurveExcess.fibre_generates x hgenf
  have hlog := CurveInequality.nonconstant_coordinates (CurveContactFamily.fibre x) hgenlog htrdeg
  have hordinary := logarithmic_fibre hres hfinite D c gap ht x hc hgenlog htrdeg hlog
  have hxf : ∃ i, Transcendental ℂ (LemniscatePlaceContact.fibre x i) := by rwa [hzf] at hz
  have hplace := places_fibre_eq_logarithmic hfinite x c hxf hlog
  have hcontact := contact_fibre_eq_logarithmic hres hfinite x c hxf hlog
    (jetWeights B w)
  have hdegree := weightedDegree_fibre_eq_logarithmic hfinite B w x
  simp only [hzf] at hexcess
  have heq : (∑ p ∈ places hfinite (LemniscatePlaceContact.fibre x) c hxf,
      (contact hres hfinite (LemniscatePlaceContact.fibre x) c hxf
        (by change (0 : E)^3-0=(0 : E)^2; ring)
        (jetWeights B w) p : ℝ)) =
      ∑ p ∈ CurveContactFamily.places hfinite (CurveContactFamily.fibre x) c hlog,
        (CurveContactFamily.contact hres hfinite (CurveContactFamily.fibre x) c hlog
          (jetWeights B w) p : ℝ) := by
    simp only [hcontact, hplace]
  rw [hdegree, heq] at hexcess
  exact not_lt_of_ge hordinary hexcess

end QuadraticPi.OmegaBase2
end
