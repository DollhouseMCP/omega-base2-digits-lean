import OmegaBase2.RatioTupleExclusion
import Mathlib.Combinatorics.Pigeonhole

/-!
# Binary runs and changes of the lemniscate period

Positions start at one. A change belongs to a block only when both of its
digits do. The denominator exponent precedes the first digit of a run.
-/

namespace QuadraticPi.OmegaBase2.Schedule

open Finset Filter LemniscateInterpolationMatrix

noncomputable section

/-- Fractional digit at position i ≥ 1, choosing the terminating expansion at dyadics. -/
def binaryDigit (x : ℝ) (i : ℕ) : ℕ := (⌊(2 : ℝ)^i * x⌋ % 2).toNat

/-- Changes whose left positions lie in [a,b). -/
def changes (x : ℝ) (a b : ℕ) : Finset ℕ :=
  (Ico a b).filter fun i => binaryDigit x i ≠ binaryDigit x (i+1)

/-- The first N fractional digits have N-1 possible boundaries. -/
def digitChanges (x : ℝ) (N : ℕ) : ℕ := (changes x 1 N).card

/-- Each maximal run in [a,b) ends at a change or at the final digit. -/
def runEnds (x : ℝ) (a b : ℕ) : Finset ℕ :=
  if a < b then insert (b-1) (changes x a (b-1)) else ∅

theorem runEnds_card (x : ℝ) (a b : ℕ) (hab : a < b) :
    (runEnds x a b).card = (changes x a (b-1)).card + 1 := by
  rw [runEnds, ite_eq_left hab]
  have h : b-1 ∉ changes x a (b-1) := by simp [changes]
  exact card_insert_of_notMem h

theorem binaryDigit_le_one (x : ℝ) (i : ℕ) : binaryDigit x i ≤ 1 := by
  unfold binaryDigit
  omega

private theorem floor_step (x : ℝ) (i : ℕ) :
    ⌊(2 : ℝ)^(i+1) * x⌋ = 2 * ⌊(2 : ℝ)^i * x⌋ + (binaryDigit x (i+1) : ℤ) := by
  have h : ⌊(2 : ℝ)^i * x⌋ = ⌊(2 : ℝ)^(i+1) * x⌋ / 2 := by
    simpa [pow_succ, mul_right_comm] using
      (Int.floor_div_natCast ((2 : ℝ)^(i+1) * x) 2)
  unfold binaryDigit
  omega

/-- A constant run selects the left endpoint for zeros and the right for ones.
The left endpoint error is strict even at a terminating expansion. -/
theorem run_error (x : ℝ) (n s b : ℕ) (hb : b ≤ 1)
    (hr : ∀ i, n < i → i ≤ n+s → binaryDigit x i = b) :
    let p := ⌊(2 : ℝ)^n * x⌋ + (b : ℤ)
    let err := |x - (p : ℝ) / 2^n|
    err ≤ 1 / 2^(n+s) ∧ (b = 0 → err < 1 / 2^(n+s)) := by
  intro p err
  have he : ⌊(2 : ℝ)^(n+s) * x⌋ + (b : ℤ) = 2^s * p := by
    induction s with
    | zero => simp [p]
    | succ s ih =>
      rw [← Nat.add_assoc, floor_step, hr _ (by omega) (by omega), pow_succ]
      rw [show (2 : ℤ)^s * 2 * p = 2 * (2^s * p) by ring,
        ← ih (fun i hi his => hr i hi (by omega))]
      ring
  have he' : (⌊(2 : ℝ)^(n+s) * x⌋ : ℝ) + (b : ℝ) = 2^s * (p : ℝ) := by
    exact_mod_cast he
  have ha : err * 2^(n+s) = |2^(n+s) * x - 2^s * (p : ℝ)| := by
    unfold err
    conv => lhs; rhs; rw [← abs_of_pos (by positivity : (0 : ℝ) < 2^(n+s))]
    rw [← abs_mul, pow_add]
    congr 1
    field_simp
  have hl := Int.floor_le ((2 : ℝ)^(n+s) * x)
  have hu := Int.lt_floor_add_one ((2 : ℝ)^(n+s) * x)
  have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ (by positivity), ha, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) b]
  · intro hz
    rw [lt_div_iff₀ (by positivity), ha, abs_lt]
    rw [hz, Nat.cast_zero] at he'
    constructor <;> linarith

/-- Pigeonhole using the first run end weakly to the right of each digit. -/
theorem long_run (x : ℝ) {a b s : ℕ} (hab : a < b) (hs : 0 < s)
    (h : ((changes x a (b-1)).card + 1) * s ≤ b-a) :
    ∃ u, a ≤ u ∧ u+s ≤ b ∧ ∀ i, u ≤ i → i < u+s → binaryDigit x i = binaryDigit x u := by
  let E := insert (b-1) (changes x a (b-1))
  let R := fun i => E.filter fun e => i ≤ e
  have hR (i) (hi : i ∈ Ico a b) : (R i).Nonempty :=
    ⟨b-1, mem_filter.mpr ⟨mem_insert_self _ _, by have := mem_Ico.mp hi; omega⟩⟩
  let f := fun i => if hi : i ∈ Ico a b then (R i).min' (hR i hi) else 0
  have hf (i) (hi : i ∈ Ico a b) : f i ∈ E ∧ i ≤ f i := by
    simp only [f, dite_eq_left hi]
    exact mem_filter.mp (min'_mem _ _)
  have hsize : E.card * (s-1) < (Ico a b).card := by
    rw [show E = runEnds x a b by simp [runEnds, hab, E], runEnds_card x a b hab, Nat.card_Ico]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) h
  obtain ⟨e, he, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i hi => (hf i hi).1) hsize
  let F := (Ico a b).filter fun i => f i = e
  have hn : F.Nonempty := card_pos.mp (Nat.zero_le _ |>.trans_lt hc)
  let u := F.min' hn
  obtain ⟨hu, hfe⟩ := mem_filter.mp (show u ∈ F from min'_mem _ _)
  have hsub : F ⊆ Ico u (e+1) := by
    intro i hi
    obtain ⟨hi', hie⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨min'_le _ _ hi, Nat.lt_succ_of_le (hie ▸ (hf i hi').2)⟩
  have hlen := hc.trans_le (card_le_card hsub)
  rw [Nat.card_Ico] at hlen
  have heb : e < b := by
    rcases mem_insert.mp he with rfl | hmem
    · omega
    · have := (mem_Ico.mp (mem_filter.mp hmem).1).2
      omega
  have hua := (mem_Ico.mp hu).1
  refine ⟨u, hua, by omega, ?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ i hi ih =>
    intro his
    have heq : binaryDigit x i = binaryDigit x (i+1) := by
      by_contra hne
      have him : i ∈ R u := mem_filter.mpr ⟨mem_insert_of_mem
        (mem_filter.mpr ⟨mem_Ico.mpr (by omega), hne⟩), hi⟩
      simp only [f, dite_eq_left hu] at hfe
      have := min'_le (R u) i him
      omega
    exact heq.symm.trans (ih (by omega))

/-- Internal change positions in the block of digits [2^j,2^(j+1)). -/
def internalChanges (x : ℝ) (j : ℕ) := changes x (2^j) (2^(j+1)-1)

def marked (x : ℝ) (k J : ℕ) :=
  (range J).filter fun j => (internalChanges x j).card < T k / 256

def spacing (k : ℕ) := d k + 3

variable {k j J N : ℕ}

private theorem threshold_exact (hk : 8 ≤ k) : T k / 256 = 2^(k-8) :=
  Nat.pow_div hk (by decide : 0 < 2)

private theorem run_to_dyadic {s n : ℕ} (x : ℝ) (b : ℕ) (hb : b ≤ 1)
    (hr : ∀ i, n < i → i ≤ n+s → binaryDigit x i = b)
    (hscale : (εStar k : ℝ) * n ≤ s) :
    ∃ p : ℤ, |x - (p : ℝ) / ((2 : ℕ)^n : ℕ)| ≤
      (((2 : ℕ)^n : ℕ) : ℝ) ^ (-(1 + (εStar k : ℝ))) := by
  refine ⟨⌊(2 : ℝ)^n * x⌋ + (b : ℤ), ?_⟩
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  apply (run_error x n s b hb hr).1.trans
  rw [Real.rpow_neg (by positivity), one_div, ← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_natCast (2 : ℝ) (n+s)]
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

/-- The exponent precedes the run, so a run at the left edge can give n = 2^j - 1. -/
theorem marked_approximation (x : ℝ) (hk : 8 ≤ k) (hj : spacing k ≤ j)
    (h : (internalChanges x j).card < T k / 256) :
    ∃ n : ℕ, 2^j ≤ n+1 ∧ n < 2^(j+1) ∧
      ∃ p : ℤ, |x - (p : ℝ) / ((2 : ℕ)^n : ℕ)| ≤
        (((2 : ℕ)^n : ℕ) : ℝ) ^ (-(1 + (εStar k : ℝ))) := by
  have hjk : k ≤ j := by
    have hm := (dimension_bounds hk).1
    unfold spacing d at hj
    nlinarith
  let s : ℕ := 2^(j-(k-8))
  have hs : 0 < s := by unfold s; positivity
  have he : 2^(k-8) * s = 2^j := by
    rw [mul_comm]
    exact Nat.pow_sub_mul_pow 2 (by omega)
  have hpow : 2^(j+1) = 2^j + 2^j := by rw [pow_succ, mul_two]
  have ha : 0 < 2^j := by positivity
  have hlen : ((internalChanges x j).card + 1) * s ≤ 2^(j+1)-2^j := by
    rw [hpow, Nat.add_sub_cancel_left, ← he]
    rw [threshold_exact hk] at h
    exact Nat.mul_le_mul_right _ h
  obtain ⟨u, hu, hub, hr⟩ := long_run x (a := 2^j) (b := 2^(j+1)) (s := s)
    (by omega) hs hlen
  refine ⟨u-1, by omega, by omega, run_to_dyadic (s := s) x _ (binaryDigit_le_one x u)
    (fun i hi hi' => hr i (by omega) (by omega)) ?_⟩
  have hprod : T k * s = 128 * 2^(j+1) := by
    rw [T, ← Nat.pow_sub_mul_pow 2 hk, hpow, ← he]
    ring
  rw [εStar, t, ← mul_div_assoc, mul_one]
  push_cast
  rw [div_mul_eq_mul_div, div_le_iff₀ (by unfold T; positivity), mul_comm (s : ℝ)]
  exact_mod_cast (show 128 * (u-1) ≤ T k * s by rw [hprod]; omega)

/-- Zero-based indices ℓ,2ℓ,...,mℓ in the sorted set. -/
def selectedBlock (S : Finset ℕ) {r ℓ : ℕ} (h : r * ℓ < S.card) (i : Fin r) : ℕ :=
  S.orderEmbOfFin rfl ⟨(i.val+1)*ℓ, lt_of_le_of_lt (Nat.mul_le_mul_right ℓ i.isLt) h⟩

private theorem emb_gap {r : ℕ} (f : Fin r ↪o ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b < r) :
    f ⟨a, by omega⟩ + (b-a) ≤ f ⟨b,hb⟩ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    have h := f.strictMono (show (⟨b, by omega⟩ : Fin r) < ⟨b+1,hb⟩ from Nat.lt_succ_self b)
    have := ih (by omega)
    omega

theorem selectedBlock_spacing (S : Finset ℕ) {r ℓ : ℕ} (h : r * ℓ < S.card) :
    (∀ i, selectedBlock S h i ∈ S ∧ ℓ ≤ selectedBlock S h i) ∧
    ∀ a b : Fin r, a.val + 1 = b.val → selectedBlock S h a + ℓ ≤ selectedBlock S h b := by
  have hr (i : Fin r) : (i.val+1)*ℓ < S.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right ℓ i.isLt) h
  constructor
  · intro i
    refine ⟨orderEmbOfFin_mem S rfl _, ?_⟩
    have hg := emb_gap (S.orderEmbOfFin rfl) (Nat.zero_le _) (hr i)
    have hl : ℓ ≤ (i.val+1)*ℓ := by rw [Nat.succ_mul]; omega
    unfold selectedBlock
    omega
  · intro a b hab
    have he : (b.val+1)*ℓ = (a.val+1)*ℓ + ℓ := by rw [← hab, Nat.succ_mul (a.val+1)]
    have hg := emb_gap (S.orderEmbOfFin rfl)
      (show (a.val+1)*ℓ ≤ (b.val+1)*ℓ by omega) (hr b)
    rw [show (b.val+1)*ℓ - (a.val+1)*ℓ = ℓ by omega] at hg
    exact hg

private theorem dyadic_weight {n : ℕ} (hj : 2 ≤ j)
    (hl : 2^j ≤ n+1) (hu : n < 2^(j+1)) :
    let w := ⌈Real.log ((2 : ℕ)^n : ℕ)⌉₊
    1 ≤ n ∧ 2^j < 2*w ∧ w < 3*2^j := by
  have h4 : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  rw [pow_succ] at hu
  refine ⟨by omega, ?_⟩
  have hl' : (2 : ℝ)^j ≤ n + 1 := by exact_mod_cast hl
  have hu' : (n : ℝ) < 2^j * 2 := by exact_mod_cast hu
  have h4' : (4 : ℝ) ≤ 2^j := by exact_mod_cast h4
  have hlog : Real.log ((2 : ℕ)^n : ℕ) = n * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  rw [hlog]
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hlo := Nat.le_ceil ((n : ℝ) * Real.log 2)
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) * Real.log 2 by positivity)
  constructor
  · have : (2 : ℝ)^j < 2 * (⌈(n : ℝ) * Real.log 2⌉₊ : ℝ) := by
      nlinarith [Real.log_two_gt_d9]
    exact_mod_cast this
  · have : (⌈(n : ℝ) * Real.log 2⌉₊ : ℝ) < 3 * (2 : ℝ)^j := by
      nlinarith [Real.log_two_lt_d9]
    exact_mod_cast this

/-- More marked blocks would produce the forbidden written tuple. -/
theorem marked_card_le (hk : 8 ≤ k) (J : ℕ) :
    (marked Lemniscate.Omega k J).card ≤ m k * spacing k := by
  by_contra! h
  let S := marked Lemniscate.Omega k J
  let f : Fin (m k) → ℕ := selectedBlock S h
  obtain ⟨hf, hgap⟩ := selectedBlock_spacing S h
  have happ (i : Fin (m k)) := marked_approximation Lemniscate.Omega hk (hf i).2
    (mem_filter.mp (hf i).1).2
  choose n hl hu hp using happ
  choose p herr using hp
  let w := fun i => ⌈Real.log ((2 : ℕ)^n i : ℕ)⌉₊
  have hw (i) : 1 ≤ n i ∧ 2^f i < 2*w i ∧ w i < 3*2^f i :=
    dyadic_weight (le_trans (by unfold spacing; omega) (hf i).2) (hl i) (hu i)
  have he : 2^spacing k = 8 * D k := by rw [spacing, pow_add, D, mul_comm]; rfl
  apply ratio_tuple_exclusion hk
  refine ⟨p, n, fun i => (hw i).1, herr, ?_, ?_⟩
  · let i : Fin (m k) := ⟨0, (baseData hk).m_pos⟩
    have hi : 8 * D k ≤ 2^f i := he ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (hf i).2
    have hb := (hw i).2.1
    have hfirst : 4 * D k < w i := by omega
    change (D k : ℚ) < (w i : ℚ)
    exact_mod_cast (show D k < w i by omega)
  · intro a b hab
    have hpow : 2^(f a + spacing k) ≤ 2^f b :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (hgap a b hab)
    rw [pow_add, he] at hpow
    have ha := Nat.mul_le_mul_left (D k) (hw a).2.2.le
    have hb := (hw b).2.1
    have hsep : D k * w a < w b := by nlinarith
    change (D k : ℚ) * (w a : ℚ) < (w b : ℚ)
    exact_mod_cast hsep

private theorem internal_subset (x : ℝ) (hj : j < J) (hN : 2^J ≤ N) :
    internalChanges x j ⊆ changes x 1 N := by
  intro i hi
  obtain ⟨hi, hc⟩ := mem_filter.mp hi
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  have hu := (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans hN
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨le_trans (by positivity : 0 < 2^j) ha, by omega⟩, hc⟩

/-- The omitted edges between blocks cost nothing. -/
theorem internalChanges_sum_le (x : ℝ) (hN : 2^J ≤ N) :
    ∑ j ∈ range J, (internalChanges x j).card ≤ digitChanges x N := by
  have hd {a b : ℕ} (hab : a < b) : Disjoint (internalChanges x a) (internalChanges x b) := by
    refine disjoint_left.mpr ?_
    intro i hi hi'
    have hu := (mem_Ico.mp (mem_filter.mp hi).1).2
    have hl := (mem_Ico.mp (mem_filter.mp hi').1).1
    have : 2^(a+1) ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) hab
    omega
  have hp : (↑(range J) : Set ℕ).PairwiseDisjoint (internalChanges x) := by
    intro a _ b _ hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact hd h
    · exact (hd h).symm
  rw [← card_biUnion hp]
  refine card_le_card ?_
  intro i hi
  obtain ⟨j, hj, hij⟩ := mem_biUnion.mp hi
  exact internal_subset x (mem_range.mp hj) hN hij

theorem digitChanges_lower_finite (hk : 8 ≤ k) (hN : 2^J ≤ N) :
    T k / 256 * (J - m k * spacing k) ≤ digitChanges Lemniscate.Omega N := by
  let S := marked Lemniscate.Omega k J
  let U := range J \ S
  have hU : J - m k * spacing k ≤ U.card := by
    rw [show U = range J \ S from rfl, card_sdiff_of_subset
      (show S ⊆ range J from filter_subset _ _), card_range]
    exact Nat.sub_le_sub_left (marked_card_le hk J) J
  calc
    _ ≤ T k / 256 * U.card := Nat.mul_le_mul_left _ hU
    _ = ∑ _j ∈ U, T k / 256 := by simp [mul_comm]
    _ ≤ ∑ j ∈ U, (internalChanges Lemniscate.Omega j).card := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hr,hn⟩ := mem_sdiff.mp hj
      exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hr,h⟩)
    _ ≤ ∑ j ∈ range J, (internalChanges Lemniscate.Omega j).card :=
      sum_le_sum_of_subset (sdiff_subset)
    _ ≤ _ := internalChanges_sum_le _ hN

theorem block_loss_le (hk : 8 ≤ k) :
    m k * spacing k ≤ 320001 * k^3 * T k^4 := by
  have ht : 256 ≤ T k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hsmall : 300 ≤ k^2 * T k^2 := by
    have : 300 ≤ T k^2 := by nlinarith
    exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
  unfold spacing d m
  nlinarith only [Nat.mul_le_mul_right (k * T k^2) hsmall]

/-- Integer scale. Use the dyadic order of J in the cubic factor, then take
the dyadic order of the quotient before dividing by four. -/
def digitScale (J : ℕ) : ℕ :=
  Nat.log 2 (J / (2^20 * (Nat.log 2 J)^3)) / 4

private theorem cubic_margin {L : ℕ} (hL : 72 ≤ L) :
    2^32 * (2^20 * L^3) ≤ 2^L := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ L hL ih =>
    have h : (L+1)^3 ≤ 2*L^3 := by
      nlinarith [Nat.mul_le_mul_right (L^2) hL, Nat.mul_le_mul_right L hL]
    rw [pow_succ 2 L]
    linarith only [ih, h]

theorem digitScale_bounds (hJ : 2^72 ≤ J) :
    let k := digitScale J
    let L := Nat.log 2 J
    8 ≤ k ∧ 2 * (m k * spacing k) < J ∧ J ≤ 2^24 * L^3 * T k^4 := by
  intro k L
  let B := 2^20 * L^3
  let Q := J / B
  have hL : 72 ≤ L := Nat.le_log_of_pow_le (by decide) hJ
  have hB : 0 < B := by unfold B; positivity
  have hQ : 2^32 ≤ Q := (Nat.le_div_iff_mul_le hB).mpr
    ((cubic_margin hL).trans (Nat.pow_log_le_self 2 (by omega)))
  have hk : 8 ≤ k := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hQ
    change 8 ≤ Nat.log 2 Q / 4
    omega
  have hkL : k ≤ L := (Nat.div_le_self _ 4).trans (Nat.log_mono_right (Nat.div_le_self J B))
  have hlow : T k^4 * B ≤ J := by
    rw [T, ← pow_mul, ← Nat.le_div_iff_mul_le hB]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self (Nat.log 2 Q) 4)).trans
      (Nat.pow_log_le_self 2 (by omega : Q ≠ 0))
  refine ⟨hk, ?_, ?_⟩
  · have ht : 0 < T k := by unfold T; positivity
    calc
      _ ≤ 2 * (320001 * k^3 * T k^4) := Nat.mul_le_mul_left _ (block_loss_le hk)
      _ ≤ 2 * (320001 * L^3 * T k^4) := by gcongr
      _ < T k^4 * B := by
        unfold B
        linarith only [show 0 < L^3 * T k^4 by positivity]
      _ ≤ J := hlow
  · have hu : Q < 2^(k*4+4) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) Q).trans_le
      (Nat.pow_le_pow_right (by decide) (by change (Nat.log 2 Q).succ ≤ Nat.log 2 Q / 4 * 4 + 4; omega))
    have h := (Nat.div_lt_iff_lt_mul hB).mp hu
    rw [pow_add, pow_mul] at h
    unfold T
    unfold B at h
    linarith only [h]

/-- Two elementary comparisons between the integer scales and natural logarithms. -/
private theorem log_bounds (hJ : 4 ≤ Nat.log 2 N) :
    0 < Real.log N ∧ Real.log N ≤ Nat.log 2 N ∧
    (Nat.log 2 (Nat.log 2 N) : ℝ) ≤ 4 * Real.log (Real.log N) := by
  let J := Nat.log 2 N
  let L := Nat.log 2 J
  have hn : N ≠ 0 := by intro h; simp [h] at hJ
  have hj : 4 ≤ J := hJ
  have hl : 2 ≤ L := Nat.le_log_of_pow_le (by decide) hj
  have hj' : (4 : ℝ) ≤ J := by exact_mod_cast hj
  have hl' : (2 : ℝ) ≤ L := by exact_mod_cast hl
  have logpow {a b : ℕ} (h : 2^a ≤ b) : (a : ℝ) * Real.log 2 ≤ Real.log b := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h)
  have hlow : (J : ℝ) ≤ 2 * Real.log N := by
    nlinarith [logpow (a := J) (Nat.pow_log_le_self 2 hn), Real.log_two_gt_d9]
  have hpos : 0 < Real.log N := by linarith
  refine ⟨hpos, ?_, ?_⟩
  · have hu : (N : ℝ) < 2^(J+1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have h := Real.log_le_log (by positivity : (0 : ℝ) < N) hu.le
    rw [Real.log_pow] at h
    push_cast at h
    change Real.log N ≤ J
    nlinarith [Real.log_two_lt_d9]
  · have h := (logpow (a := L) (Nat.pow_log_le_self 2 (by omega : J ≠ 0))).trans
      (Real.log_le_log (by positivity) hlow)
    rw [Real.log_mul (by norm_num) hpos.ne'] at h
    change (L : ℝ) ≤ 4 * Real.log (Real.log N)
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private theorem half_blocks (hk : 8 ≤ k) (hN : 2^J ≤ N)
    (hloss : 2 * (m k * spacing k) ≤ J) :
    (J : ℝ) * T k ≤ 512 * (digitChanges Lemniscate.Omega N : ℝ) := by
  have he : 256 * (T k / 256) = T k := by
    rw [threshold_exact hk, mul_comm]
    exact Nat.pow_sub_mul_pow 2 hk
  have h : J * T k ≤ 512 * digitChanges Lemniscate.Omega N := by
    calc
      _ ≤ 2 * (J - m k * spacing k) * T k := Nat.mul_le_mul_right _ (by omega)
      _ = 512 * (T k / 256 * (J - m k * spacing k)) := by
        linear_combination (norm := ring) 2 * (J - m k * spacing k) * he.symm
      _ ≤ _ := Nat.mul_le_mul_left _ (digitChanges_lower_finite hk hN)
  exact_mod_cast h

/-- Clearing the fourth roots leaves only an integer comparison of constants. -/
private theorem rate_of_bounds {y z j l t c : ℝ}
    (hy : 0 < y) (hz : 0 < z) (hl : 0 ≤ l) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hyj : y ≤ j) (hlz : l ≤ 4*z) (hu : j ≤ 2^24 * l^3 * t^4)
    (hcount : j*t ≤ 512*c) :
    (2 : ℝ)^(-17 : ℤ) * y^((5 : ℝ)/4) / z^((3 : ℝ)/4) ≤ c := by
  have hj := hy.trans_le hyj
  have hp : y^5 ≤ (2^17 * c)^4 * z^3 := by
    calc
      _ ≤ j^5 := by gcongr
      _ = j * j^4 := by ring
      _ ≤ (2^24 * (4*z)^3 * t^4) * j^4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hu.trans (by gcongr)
      _ = 2^30 * (j*t)^4 * z^3 := by ring
      _ ≤ 2^30 * (512*c)^4 * z^3 := by gcongr
      _ ≤ (2^17 * c)^4 * z^3 := by
        linarith only [show 0 ≤ c^4 * z^3 by positivity]
  rw [div_le_iff₀ (by positivity), show (2 : ℝ)^(-17 : ℤ) = ((2 : ℝ)^17)⁻¹ by norm_num,
    inv_mul_le_iff₀ (by positivity), ← mul_assoc]
  apply le_of_pow_le_pow_left₀ (show (4 : ℕ) ≠ 0 by decide) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hy.le, ← Real.rpow_mul_natCast hz.le]
  norm_num
  norm_num at hp
  exact hp

/-- Explicit binary digit-change rate for the integral-defined lemniscate period. -/
theorem omega_binary_digitChanges_lower (N : ℕ) (hJ : 2^72 ≤ Nat.log 2 N) :
    (2 : ℝ)^(-17 : ℤ) * (Real.log N)^((5 : ℝ)/4) /
      (Real.log (Real.log N))^((3 : ℝ)/4) ≤ (digitChanges Lemniscate.Omega N : ℝ) := by
  let J := Nat.log 2 N
  let L := Nat.log 2 J
  let k := digitScale J
  have hn : N ≠ 0 := by intro h; simp [h] at hJ
  obtain ⟨hk, hloss, hu⟩ := digitScale_bounds hJ
  obtain ⟨hy, hyj, hlz⟩ := log_bounds (le_trans (by decide) hJ)
  have hl : 72 ≤ L := Nat.le_log_of_pow_le (by decide) hJ
  have hz : 0 < Real.log (Real.log N) := by
    have hl' : (72 : ℝ) ≤ L := by exact_mod_cast hl
    change (L : ℝ) ≤ _ at hlz
    linarith
  exact rate_of_bounds hy hz (Nat.cast_nonneg L) (Nat.cast_nonneg (T k)) (Nat.cast_nonneg _)
    hyj hlz (by exact_mod_cast hu) (half_blocks hk (Nat.pow_log_le_self 2 hn) hloss.le)

private theorem eventually_log_ge (a : ℕ) : ∀ᶠ N : ℕ in atTop, a ≤ Nat.log 2 N := by
  filter_upwards [eventually_ge_atTop (2^a : ℕ)] with N hN
  exact Nat.le_log_of_pow_le (by decide) hN

theorem omega_binary_digitChanges_eventually :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ)^(-17 : ℤ) * (Real.log N)^((5 : ℝ)/4) /
      (Real.log (Real.log N))^((3 : ℝ)/4) ≤ (digitChanges Lemniscate.Omega N : ℝ) := by
  filter_upwards [eventually_log_ge (2^72)] with N hN
  exact omega_binary_digitChanges_lower N hN

/-- Qualitative comparison. Fix a scale first, then absorb its entire block loss. -/
theorem omega_binary_digitChanges_superLog :
    Tendsto (fun N : ℕ => (digitChanges Lemniscate.Omega N : ℝ) / Real.log N) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (512 * M) (by norm_num : (1 : ℝ) < 2)
  let k := max 8 a
  have hk : 8 ≤ k := le_max_left _ _
  have ht : 512 * M ≤ (T k : ℝ) := by
    unfold T
    push_cast
    exact ha.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  filter_upwards [eventually_log_ge 4, eventually_log_ge (2 * (m k * spacing k))] with N hJ hloss
  have hn : N ≠ 0 := by intro h; simp [h] at hJ
  obtain ⟨hy, hyj, _⟩ := log_bounds hJ
  have hc := half_blocks hk (Nat.pow_log_le_self 2 hn) hloss
  rw [le_div_iff₀ hy]
  linarith only [hc, mul_le_mul_of_nonneg_left ht hy.le,
    mul_le_mul_of_nonneg_right hyj (Nat.cast_nonneg (α := ℝ) (T k))]

end

end QuadraticPi.OmegaBase2.Schedule
