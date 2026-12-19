import OmegaBase2.RatioCurveInequality
import QuadraticPi.LemniscateGlobalInterpolationThresholds
import QuadraticPi.LemniscateInterpolationMatrix
import OAI.NumberTheory.PiExponent.Ampleness.GlobalBlowupJetSurjectivity
import QuadraticPi.LemniscateBlowupPolarization
import QuadraticPi.LemniscateCurveModel
import QuadraticPi.LemniscateCurveHyperplaneDegree
import QuadraticPi.LemniscateCurveExceptionalDegree
import QuadraticPi.LemniscateJetPackets
import OAI.NumberTheory.PiExponent.Ampleness.NumericalAmplenessTheorem

/-!
# From ratio gaps to nonzero selected minors

Adapted from the cubic distribution's LemniscateBlowupAmple and
LemniscateGlobalInterpolationTheorem. Only the affine curve bound changes.
All bundles, packets and matrices use the original jet weights.
-/
noncomputable section
namespace QuadraticPi.OmegaBase2
open LemniscateBlowupGeometry
open AlgebraicGeometry CategoryTheory
open OAI OAI.PiExponent OAI.PiExponentSeshadri.Geometry
open SeparatedWeightPA LemniscateInterpolation NumericalAmpleness
open GenericCurveMargin
open scoped BigOperators

section
variable (B : BaseData) (w : Fin B.m → ℚ) (hw : ∀ i, 0 < w i)
  (s : LemniscateFixedJetScale.Scale B w) (c : Fin B.K → Fin B.m → ℂ)
  (hc : CoordinatewiseDistinct c)
  {σ : ℚ} (D : Margins B w σ) (gap : Gaps B w σ) (ht : (1+σ)*B.theta < 1)

include hc D gap ht in
theorem affine_curve_margin (C : IntegralCurve (blowup B w hw s c))
    (hn : ¬ ∃ x : compactification B w s,
      Set.range (C.embedding ≫ projection B w hw s c) ⊆ ({x} : Set _))
    (hm : ∃ z : C.scheme,
      (C.embedding ≫ projection B w hw s c) z ∈ (affineChart B w hw s).opensRange) :
    uniformMargin B w hw s c σ *
      (curveDegree (structureMap B w hw s c) (H B w hw s c) C : ℝ) ≤
        (curveDegree (structureMap B w hw s c) (interpolationBundle B w hw s c) C : ℝ) := by
  obtain ⟨r⟩ := LemniscateCurveModel.existsModelData B w hw s c C hn hm
  let := r.field
  let := r.algebra
  let := r.essFiniteType
  have hA := LemniscateCurveModel.hyperplane_degree B w hw s c C r
  have hJ := LemniscateCurveModel.exceptional_degree B w hw s c C
    (LemniscateJetPackets.coordinatewiseDistinct_injective B.m_pos c hc) r
  have hbound := weighted_curve_inequality D r.coordinates c
    (LemniscateCurveModel.cubicRelation B w hw s c C r) gap ht hc r.coordinates_generate r.trdeg_one
  change (1+(σ : ℝ)) * LemniscateCurveModel.contactSum B w hw s c C r ≤
    CurveContactSum.weightedDegree
      (CurveParameterFinite.finite_over_every_parameter ℂ r.E r.trdeg_one)
      r.coordinates (sourceWeights B w) at hbound
  apply margin_of_nonnegative_degree (structureMap B w hw s c)
    (A B w hw s c) (J B w hw s c) (ampleExponent B w hw s c)
    (ampleExponent_gt_one B w hw s c) (H_ample B w hw s c) σ
    (by exact_mod_cast D.pos) C
  rw [hA,hJ]
  have hscaled := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg s.radius : (0:ℝ)≤s.radius)
  nlinarith

include hc D gap ht in
/-- One positive margin works for every integral curve on the actual blowup. -/
theorem uniform_curve_margin :
    ∀ C : IntegralCurve (blowup B w hw s c),
      uniformMargin B w hw s c σ *
        (curveDegree (structureMap B w hw s c) (H B w hw s c) C : ℝ) ≤
          (curveDegree (structureMap B w hw s c) (interpolationBundle B w hw s c) C : ℝ) := by
  classical
  intro C
  by_cases hn : ∃ x : compactification B w s,
      Set.range (C.embedding ≫ projection B w hw s c) ⊆ ({x} : Set _)
  · obtain ⟨x,hx⟩ := hn
    exact contracted_curve_margin B w hw s c (by exact_mod_cast D.pos) C x hx
  · by_cases hm : ∃ z : C.scheme,
        (C.embedding ≫ projection B w hw s c) z ∈ (affineChart B w hw s).opensRange
    · exact affine_curve_margin B w hw s c hc D gap ht C hn hm
    · exact outside_chart_curve_margin B w hw s c (by exact_mod_cast D.pos) C
        (fun z hz => hm ⟨z,hz⟩)

include hc D gap ht in
/-- Genuine ampleness of the fixed interpolation bundle. The bootstrap
exponent is absent from the bundle and from the center-independent scale. -/
theorem interpolationBundle_ample : (interpolationBundle B w hw s c).IsAmple :=
  NumericalAmpleness.isAmple_of_uniform_curve_margin (structureMap B w hw s c)
    (H B w hw s c) (interpolationBundle B w hw s c) (H_ample B w hw s c)
    (uniformMargin B w hw s c σ)
    (uniformMargin_pos B w hw s c (by exact_mod_cast D.pos))
    (uniform_curve_margin B w hw s c hc D gap ht)

end

theorem actual_blowupBundle_ample (B : BaseData) (w : Fin B.m → ℚ)
    {σ : ℚ} (d : Margins B w σ) (gap : Gaps B w σ) (ht : (1+σ)*B.theta < 1)
    (s : LemniscateFixedJetScale.Scale B w)
    (c : Fin B.K → Fin B.m → ℂ) (hc : CoordinatewiseDistinct c) :
    (BlowupJetSurjectivity.blowupBundle
      (LemniscateBlowupGeometry.centerIdeal B w d.weights s c)
      (LemniscateBlowupGeometry.hyperplane B w s)).IsAmple := by
  apply AmpleIso.isAmple_of_sheaf_iso
    (LemniscateBlowupGeometry.interpolationBundle B w d.weights s c)
    (BlowupJetSurjectivity.blowupBundle
      (LemniscateBlowupGeometry.centerIdeal B w d.weights s c)
      (LemniscateBlowupGeometry.hyperplane B w s))
    (moduleTensorComm (LemniscateBlowupGeometry.A B w d.weights s c).sheaf
      (LemniscateBlowupGeometry.J B w d.weights s c).sheaf)
  exact interpolationBundle_ample B w d.weights s c hc d gap ht

/-- The modulus is fixed before the centers. The threshold may depend on them. -/
theorem actual_eventual_packetMap_of_ample (B : BaseData) (w : Fin B.m → ℚ)
    {σ : ℚ} (d : Margins B w σ) (gap : Gaps B w σ) (ht : (1+σ)*B.theta < 1) :
    ∃ R : ℕ, 0 < R ∧ ∀ c : Fin B.K → Fin B.m → ℂ, CoordinatewiseDistinct c →
      ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → R ∣ H →
        Function.Surjective (LemniscateInterpolation.packetMap B w c H) := by
  let s := LemniscateFixedJetScale.chooseScale B w d.weights
  refine ⟨s.radius, s.radius_pos, fun c hc => ?_⟩
  exact LemniscateGlobalInterpolation.actual_eventual_packetMap_of_ample B w d.weights s c hc
    (actual_blowupBundle_ample B w d gap ht s c hc)

open LemniscateInterpolationMatrix

/-- Grid points are separated within each column, even for equal written fractions. -/
theorem dyadic_centers_distinct (B : BaseData) (N : ℕ) (hK : B.K = N^2)
    (p : Fin B.m → ℤ) (n : Fin B.m → ℕ) (hp : ∀ i, p i ≠ 0) :
    CoordinatewiseDistinct (centersForEPA B N hK p (fun i => 2 ^ n i)) :=
  centersForEPA_distinct B N hK p _ hp (fun _ => by positivity)

section
variable (B : BaseData) (N : ℕ) (hK : B.K = N^2)
  (p : Fin B.m → ℤ) (q : Fin B.m → ℕ) (hp : ∀ i, p i ≠ 0) (hq : ∀ i, 2 ≤ q i)
  {σ : ℚ} (d : Margins B (rationalLogWeights q) σ)
  (gap : Gaps B (rationalLogWeights q) σ) (ht : (1+σ)*B.theta < 1)

include hK hp hq d gap ht in
theorem matrix_surjective_of_epa_packet :
    ∃ R : ℕ, 0 < R ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → R ∣ H →
      ∀ S : ℕ, (H : ℚ) ≤ (S : ℚ) * B.v0 → ∀ F : ℝ, 1 / (B.theta : ℝ) ≤ F →
        Function.Surjective (LemniscateDeterminant.matrix N S
          (B.w0 : ℝ) (B.v0 : ℝ) (B.theta : ℝ) F (H : ℝ) p q).mulVecLin := by
  obtain ⟨R, hR, hc⟩ := actual_eventual_packetMap_of_ample B _ d gap ht
  obtain ⟨H₀, hH⟩ := hc _ (centersForEPA_distinct B N hK p q hp (fun i => by
    have := hq i
    omega))
  refine ⟨R, hR, H₀, fun H hlarge hdiv S hS F hF => ?_⟩
  exact LemniscateInterpolationMatrix.matrix_surjective_of_epa_packet B N S H F hK p q hq hS
    (localLogOrders_weight_bound B q hq F hF) (hH H hlarge hdiv)

include hK hp hq d gap ht in
/-- Every sufficiently large multiple works, with the actual truncation ceiling. -/
theorem exists_selectedMinor_of_surjective :
    ∃ R : ℕ, 0 < R ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → R ∣ H →
      ∀ F : ℝ, 1 / (B.theta : ℝ) ≤ F →
        ∃ selection : LemniscateDeterminant.Row N B.v0 B.theta (MatrixArithmetic.logWeights q) H →
            LemniscateDeterminant.Column B.w0 (MatrixArithmetic.logWeights q) H,
          Function.Injective selection ∧
            (LemniscateDeterminant.selectedMinor N ⌈(H : ℚ) / B.v0⌉₊ B.w0 B.v0
              B.theta F H p q selection).det ≠ 0 := by
  obtain ⟨R, hR, H₀, h⟩ := matrix_surjective_of_epa_packet B N hK p q hp hq d gap ht
  refine ⟨R, hR, H₀, fun H hlarge hdiv F hF => ?_⟩
  exact LemniscateDeterminant.exists_selectedMinor_of_surjective N _ _ _ _ F H p q
    (h H hlarge hdiv _ ((div_le_iff₀ B.v0_pos).mp (Nat.le_ceil _)) F hF)

end
end QuadraticPi.OmegaBase2
