module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter Topology MeasureTheory.Measure
open scoped NNReal

open Set Metric MeasureTheory
open scoped ENNReal

namespace Erdos1154

/-!
The results on covers use the actual Hausdorff measure and dimension from
Mathlib. The geometric reduction uses two explicit assumptions, named
PlanarEstimate and Trapping. They are hypotheses, not added axioms.
-/

/-- The set visited on arbitrarily late levels of a sequence of covers. -/
def visits {X : Type*} {ι : ℕ → Type*} (f : ∀ n, ι n → Set X) : Set X :=
  {x | ∀ N : ℕ, ∃ n ≥ N, ∃ i : ι n, x ∈ f n i}

section Cover

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {ι : ℕ → Type*} [∀ n, Countable (ι n)] (f : ∀ n, ι n → Set X)

/-- If there is a uniform diameter bound tending to zero and the total cost
is finite, the limsup has zero Hausdorff measure, without any measurability
hypothesis on the cells or the object that they cover. -/
theorem visits_null (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0)) (hrm : Antitone r)
    (hs : ∀ n i, ediam (f n i) ≤ r n) (d : ℝ)
    (hf : ∑' n, ∑' i, ediam (f n i) ^ d ≠ ∞) :
    hausdorffMeasure d (visits f) = 0 := by
  let c (N : ℕ) (i : Σ k : ℕ, ι (k + N)) := f (i.1 + N) i.2
  have hd : ∀ᶠ N in atTop, ∀ i, ediam (c N i) ≤ r N :=
    Eventually.of_forall fun N i => (hs _ _).trans (hrm (Nat.le_add_left N i.1))
  have hc : ∀ᶠ N in atTop, visits f ⊆ ⋃ i, c N i := by
    apply Eventually.of_forall
    intro N x hx
    obtain ⟨n, hn, i, hi⟩ := hx N
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact mem_iUnion.mpr ⟨⟨k,i⟩,hi⟩
  have h := hausdorffMeasure_le_liminf_tsum d (visits f) r hr c hd hc
  have ht := ENNReal.tendsto_sum_nat_add (fun n => ∑' i, ediam (f n i) ^ d) hf
  have eq : (fun N => ∑' i, ediam (c N i) ^ d) =
      fun N => ∑' k, ∑' i, ediam (f (k+N) i) ^ d := by
    funext N
    rw [tsum_sigma']
  rw [eq, ht.liminf_eq] at h
  exact nonpos_iff_eq_zero.mp h

end Cover

section Slalom

private theorem half_lt : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)

/-- A square length in the exponent dominates the logarithmic width.
This estimate uses extended nonnegative reals throughout. -/
theorem square_cost (B n : ℕ) (d : ℝ) (hn : n ≤ B) (hd : 2 ≤ B*d) :
    (2 : ℝ≥0∞)^B * ((2 : ℝ≥0∞)⁻¹ ^ (B*B)) ^ d ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  let r : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hp : (2 : ℝ≥0∞)^B = r ^ (-(B : ℝ)) := by
    rw [ENNReal.rpow_neg, ENNReal.rpow_natCast]
    simp [r, ENNReal.inv_pow]
  rw [hp, ← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_natCast _ n,
      ← ENNReal.rpow_add _ _ (by simp [r]) (by simp [r])]
  apply ENNReal.rpow_le_rpow_of_exponent_ge half_lt.le
  rw [Nat.cast_mul]
  have hnn : (n : ℝ) ≤ B := Nat.cast_le.mpr hn
  have hm := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg B)
  rw [← mul_assoc] at hm
  linarith

variable {X : Type*} [EMetricSpace X]
variable {B width : ℕ → ℕ} (f : ∀ n, Fin (width n) → Set X)

theorem slalom_cost (hc : ∀ n, width n ≤ 2 ^ B n)
    (hs : ∀ n i, ediam (f n i) ≤ (2 : ℝ≥0∞)⁻¹ ^ (B n * B n))
    (d : ℝ) (hd : 0 < d) {k n : ℕ} (hle : n ≤ B k) (hl : 2 ≤ B k*d) :
    ∑' i, ediam (f k i) ^ d ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [tsum_fintype]
  have h := Finset.sum_le_card_nsmul Finset.univ (fun i => ediam (f k i) ^ d)
    (((2 : ℝ≥0∞)⁻¹ ^ (B k * B k)) ^ d)
    (fun i _ => ENNReal.rpow_le_rpow (hs k i) hd.le)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hw : (width k : ℝ≥0∞) ≤ 2 ^ B k := by exact_mod_cast hc k
  exact h.trans ((mul_le_mul_left hw _).trans (square_cost (B k) n d hle hl))

omit [EMetricSpace X] in
theorem visits_shift (K : ℕ) :
    visits f ⊆ visits (fun k => f (k+K)) := by
  intro x hx n
  obtain ⟨m, hm, i, hi⟩ := hx (n+K)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left K n).trans hm)
  exact ⟨k, Nat.le_of_add_le_add_right hm, i, hi⟩

theorem slalom_null [MeasurableSpace X] [BorelSpace X]
    (hB : ∀ n, n ≤ B n) (hc : ∀ n, width n ≤ 2 ^ B n)
    (hs : ∀ n i, ediam (f n i) ≤ (2 : ℝ≥0∞)⁻¹ ^ (B n * B n))
    (d : ℝ) (hd : 0 < d) : hausdorffMeasure d (visits f) = 0 := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2/d)
  have hl (k : ℕ) : 2 ≤ B (k+K)*d :=
    (div_le_iff₀ hd).mp (hK.le.trans (Nat.cast_le.mpr
      ((Nat.le_add_left K k).trans (hB _))))
  apply nonpos_iff_eq_zero.mp
  apply (measure_mono (visits_shift f K)).trans
  apply le_of_eq
  apply visits_null _ (fun n => (2 : ℝ≥0∞)⁻¹ ^ n)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one half_lt)
    (fun _ _ h => pow_le_pow_of_le_one (by simp) half_lt.le h)
  · intro n i
    apply (hs (n+K) i).trans
    apply pow_le_pow_of_le_one (by simp) half_lt.le
    have h := (Nat.le_add_right n K).trans (hB (n+K))
    exact h.trans (Nat.le_mul_self _)
  · have h := tsum_le_tsum (fun n => slalom_cost f hc hs d hd
      ((Nat.le_add_right n K).trans (hB _)) (hl n))
    rw [ENNReal.tsum_geometric_two] at h
    exact ne_top_of_le_ne_top (by norm_num) h

theorem slalom_dim_zero [MeasurableSpace X] [BorelSpace X]
    (hB : ∀ n, n ≤ B n) (hc : ∀ n, width n ≤ 2 ^ B n)
    (hs : ∀ n i, ediam (f n i) ≤ (2 : ℝ≥0∞)⁻¹ ^ (B n * B n)) :
    dimH (visits f) = 0 := by
  apply nonpos_iff_eq_zero.mp
  apply dimH_le
  intro d h
  rcases eq_or_lt_of_le d.2 with he | hp
  · have h0 : d = 0 := Subtype.ext he.symm
    simp [h0]
  · rw [slalom_null f hB hc hs d hp] at h
    exact (ENNReal.zero_ne_top h).elim

end Slalom


/-!
## A conditional reduction for Erdős problem 1154

The abstract inputs are explicitly quantified. The first is a graph chart of
the planar Furstenberg theorem of Ren and Wang. The second is the conclusion
of the tail and reflection arguments, expressed as a small inverse image.
Neither of these inputs is asserted to be proved by this file.
-/

noncomputable def lineDim (X : Set ℝ) : ℝ := (dimH X).toReal

noncomputable def planeDim (P : Set (ℝ × ℝ)) : ℝ := (dimH P).toReal

def secX (F : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Set ℝ :=
  {x | (x, p.1*x + p.2) ∈ F}

def images (X : Set ℝ) (P : Set (ℝ × ℝ)) : Set ℝ :=
  {y | ∃ x ∈ X, ∃ p ∈ P, y = p.1*x + p.2}

def commonInputs (P : Set (ℝ × ℝ)) (E : Set ℝ) : Set ℝ :=
  {x | ∀ p ∈ P, p.1*x + p.2 ∈ E}

def PlanarEstimate : Prop :=
  ∀ (F P : Set (ℝ × ℝ)) (a : ℝ), 0 < a → a ≤ 1 → 0 < planeDim P →
    (∀ p ∈ P, a ≤ lineDim (secX F p)) →
    min (a + planeDim P) (min ((3*a + planeDim P)/2) (1+a)) ≤ planeDim F

def SmallCommonInputs : Prop :=
  ∀ (P : Set (ℝ × ℝ)) (E : Set ℝ), 2*lineDim E < planeDim P →
    dimH (commonInputs P E) = 0

def UnionEstimate : Prop :=
  ∀ (X : Set ℝ) (P : Set (ℝ × ℝ)), 0 < dimH X →
    planeDim P ≤ 2*lineDim (images X P)

theorem line_mono {X Y : Set ℝ} (h : X ⊆ Y) : lineDim X ≤ lineDim Y :=
  ENNReal.toReal_mono (Real.dimH_lt_top Y).ne (dimH_mono h)

theorem line_cap (X : Set ℝ) : lineDim X ≤ 1 := by
  have h := line_mono (subset_univ X)
  simpa only [lineDim, Real.dimH_univ, ENNReal.toReal_one] using h

theorem images_subset_iff (X : Set ℝ) (P : Set (ℝ × ℝ)) (E : Set ℝ) :
    images X P ⊆ E ↔ X ⊆ commonInputs P E := by
  constructor
  · intro h x hx p hp
    exact h ⟨x, hx, p, hp, rfl⟩
  · rintro h _ ⟨x, hx, p, hp, rfl⟩
    exact h hx p hp

theorem small_iff_union : SmallCommonInputs ↔ UnionEstimate := by
  constructor
  · intro h X P hx
    by_contra! hlt
    have hX : X ⊆ commonInputs P (images X P) :=
      (images_subset_iff X P _).mp (Subset.rfl)
    exact hx.not_ge ((dimH_mono hX).trans_eq (h P _ hlt))
  · intro h P E hlt
    by_contra hne
    have hE := (images_subset_iff (commonInputs P E) P E).mpr (Subset.rfl)
    have h1 := line_mono hE
    have h2 := h (commonInputs P E) P (pos_of_ne_zero hne)
    linarith

theorem square_lower (X : Set ℝ) (h : 0 < dimH X) :
    lineDim X ≤ planeDim (X ×ˢ X) := by
  have hne : X.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, dimH_empty] at h
    exact (lt_irrefl _ h)
  obtain ⟨x, hx⟩ := hne
  have iso : Isometry (fun y : ℝ => (y,x)) := by
    intro y z
    simp [Prod.edist_eq]
  have sub : (fun y : ℝ => (y,x)) '' X ⊆ X ×ˢ X := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨hy,hx⟩
  have hm := dimH_mono sub
  rw [iso.dimH_image] at hm
  exact ENNReal.toReal_mono (Real.dimH_lt_top _).ne hm

/-- The quantitative form of the growth step. -/
theorem ring_square_bound (rwH : PlanarEstimate) (R : Set ℝ)
    (hclosed : ∀ u ∈ R, ∀ v ∈ R, ∀ x ∈ R, u*x+v ∈ R)
    (hpos : 0 < lineDim R) :
    min (3*lineDim R) (1+lineDim R) ≤ planeDim (R ×ˢ R) := by
  have hd : 0 < dimH R := by
    apply pos_of_ne_zero
    intro hz
    simp [lineDim, hz] at hpos
  have hp := lt_of_lt_of_le hpos (square_lower R hd)
  have he := rwH (R ×ˢ R) (R ×ˢ R) (lineDim R) hpos (line_cap R) hp
    (by
      intro p hp
      exact line_mono fun x hx => ⟨hx,hclosed p.1 hp.1 p.2 hp.2 x hx⟩)
  by_contra! h
  have h3 := (lt_min_iff.mp h).1
  have h1 := (lt_min_iff.mp h).2
  apply (not_lt.mpr he)
  exact lt_min (by linarith) (lt_min (by linarith) h1)

theorem ring_square_growth (rwH : PlanarEstimate) (R : Set ℝ)
    (hclosed : ∀ u ∈ R, ∀ v ∈ R, ∀ x ∈ R, u*x+v ∈ R)
    (hpos : 0 < lineDim R) (hlt : lineDim R < 1) :
    2*lineDim R < planeDim (R ×ˢ R) :=
  lt_of_lt_of_le (lt_min (by linarith) (by linarith))
    (ring_square_bound rwH R hclosed hpos)

theorem dichotomy (rwH : PlanarEstimate) (hunion : UnionEstimate) (R : Set ℝ)
    (hclosed : ∀ u ∈ R, ∀ v ∈ R, ∀ x ∈ R, u*x+v ∈ R) :
    dimH R = 0 ∨ dimH R = 1 := by
  have ht := (Real.dimH_lt_top R).ne
  have hle : dimH R ≤ 1 := (dimH_mono (subset_univ R)).trans_eq Real.dimH_univ
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact Or.inr heq
  by_cases hz : dimH R = 0
  · exact Or.inl hz
  have ha := ENNReal.toReal_pos hz ht
  have hb : lineDim R < 1 := by
    simpa [lineDim] using (ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).mpr hlt
  have hsq := ring_square_growth rwH R hclosed ha hb
  have hu := hunion R (R ×ˢ R) (pos_of_ne_zero hz)
  have hsub : images R (R ×ˢ R) ⊆ R := by
    rintro _ ⟨x,hx,p,hp,rfl⟩
    exact hclosed p.1 hp.1 p.2 hp.2 x hx
  have him := line_mono hsub
  exfalso
  linarith

theorem ring_dichotomy (rwH : PlanarEstimate) (hunion : UnionEstimate) (R : Subring ℝ) :
    dimH (R : Set ℝ) = 0 ∨ dimH (R : Set ℝ) = 1 :=
  dichotomy rwH hunion R fun _ hu _ hv _ hx => R.add_mem (R.mul_mem hu hx) hv

theorem field_dichotomy (rwH : PlanarEstimate) (hunion : UnionEstimate) (R : Subfield ℝ) :
    dimH (R : Set ℝ) = 0 ∨ dimH (R : Set ℝ) = 1 :=
  ring_dichotomy rwH hunion R.toSubring

theorem erdos_1154_i_neg_of_estimates (rwH : PlanarEstimate) (hunion : UnionEstimate) :
    ¬ (∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ R : Subring ℝ, dimH (R : Set ℝ) = a) := by
  obtain ⟨a,ha,hb⟩ := exists_between (zero_lt_one : (0 : ℝ≥0∞) < 1)
  intro h
  obtain ⟨R,hR⟩ := h a ⟨ha.le,hb.le⟩
  rcases ring_dichotomy rwH hunion R with hzero | hone
  · exact ha.ne (hzero.symm.trans hR)
  · exact hb.ne (hR.symm.trans hone)

theorem erdos_1154_ii_neg_of_estimates (rwH : PlanarEstimate) (hunion : UnionEstimate) :
    ¬ (∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ R : Subfield ℝ, dimH (R : Set ℝ) = a) := by
  intro h
  apply erdos_1154_i_neg_of_estimates rwH hunion
  intro a ha
  obtain ⟨F,hF⟩ := h a ha
  exact ⟨F.toSubring,hF⟩


/-- Forget the coding of the slalom words, retaining just the widths
and cell diameters used to bound dimension. -/
structure ThinCover where
  B : ℕ → ℕ
  width : ℕ → ℕ
  cells : ∀ n, Fin (width n) → Set ℝ
  growth : ∀ n, n ≤ B n
  sparse : ∀ n, width n ≤ 2 ^ B n
  mesh : ∀ n i, ediam (cells n i) ≤ (2 : ℝ≥0∞)⁻¹ ^ (B n * B n)

def Trapping : Prop :=
  ∀ (P : Set (ℝ × ℝ)) (E : Set ℝ), 2*lineDim E < planeDim P →
    ∃ c : ℤ → ThinCover, commonInputs P E ⊆ ⋃ j, visits (c j).cells

theorem small_of_trapping (ht : Trapping) : SmallCommonInputs := by
  intro P E h
  obtain ⟨c,hc⟩ := ht P E h
  apply nonpos_iff_eq_zero.mp
  apply (dimH_mono hc).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro j
  exact (slalom_dim_zero (c j).cells (c j).growth (c j).sparse (c j).mesh).le

theorem union_of_trapping (ht : Trapping) : UnionEstimate :=
  small_iff_union.mp (small_of_trapping ht)

theorem conclusions_of_trapping (hp : PlanarEstimate) (ht : Trapping) :
    (∀ R : Subring ℝ, dimH (R : Set ℝ) = 0 ∨ dimH (R : Set ℝ) = 1) ∧
    (∀ F : Subfield ℝ, dimH (F : Set ℝ) = 0 ∨ dimH (F : Set ℝ) = 1) ∧
    (¬ ∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ R : Subring ℝ, dimH (R : Set ℝ) = a) ∧
    (¬ ∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ F : Subfield ℝ, dimH (F : Set ℝ) = a) := by
  have hu := union_of_trapping ht
  exact ⟨ring_dichotomy hp hu, field_dichotomy hp hu,
    erdos_1154_i_neg_of_estimates hp hu, erdos_1154_ii_neg_of_estimates hp hu⟩

end Erdos1154

#print axioms Erdos1154.visits_null
#print axioms Erdos1154.square_cost
#print axioms Erdos1154.slalom_cost
#print axioms Erdos1154.visits_shift
#print axioms Erdos1154.slalom_null
#print axioms Erdos1154.slalom_dim_zero
#print axioms Erdos1154.line_mono
#print axioms Erdos1154.line_cap
#print axioms Erdos1154.images_subset_iff
#print axioms Erdos1154.small_iff_union
#print axioms Erdos1154.square_lower
#print axioms Erdos1154.ring_square_bound
#print axioms Erdos1154.ring_square_growth
#print axioms Erdos1154.dichotomy
#print axioms Erdos1154.ring_dichotomy
#print axioms Erdos1154.field_dichotomy
#print axioms Erdos1154.erdos_1154_i_neg_of_estimates
#print axioms Erdos1154.erdos_1154_ii_neg_of_estimates
#print axioms Erdos1154.small_of_trapping
#print axioms Erdos1154.union_of_trapping
#print axioms Erdos1154.conclusions_of_trapping
