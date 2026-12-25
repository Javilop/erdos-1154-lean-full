import Mathlib
import TopologyByExample.Forcing.FiniteNorm.Definable
import E1154.CTM.DimensionIn

/-!
# Definability of good codes over a transitive model (WP1)

The internal selector of `E1154.CTM.DimensionIn` needs the relation `GoodCode Y b` ("`g` is the
graph of a plane code of exponent `b` covering `Y ∩ [-n, n]²`") to be definable over `N`, for a
set `Y` of the plane of `N` (`definable_goodCode`). We characterise it by first-order conditions
on the numbers `rd ℕ g` (`goodCode_iff`):

* `Shaped`: the set is the graph of a plane code (`codeOf`), i.e. closed under the choice of the
  pairs of naturals representing the integers, with finitely many cells at each level;
* `ExpB`: the canonical representatives of the cells at level `m` lie in a finite set of at most
  `2^{bm}` numbers (`Term.finCard` of topology-by-example);
* `CoversZ`: every coded point of `Y` in the box lies in cells of infinitely many levels, the box
  and the cells being read from the cuts of the coordinates (`natBox`, `cellP`).

All three are proved definable with topology-by-example's `rdef` and `zfdef`. With this,
`codeDim2In_le_of_bounded_parts` holds with no assumption beyond `Set2In N Y`.

**Search record (25 Dec 2026).** topology-by-example@`bc1c08a`: `FiniteNorm.Definable`
(`Term.finCard`), `FilterMiller.Calculus` (`rdef`, `Term.natPair`, `Term.finMem`),
`PartitionForcing.Definability` (`zfdef`); nothing on codes of plane sets. Mathlib: none.
`gh search code --language lean` "definable Hausdorff dimension transitive model": nothing.
-/

open Set

universe u

namespace E1154.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller ForcingToolkit.CTM

noncomputable section

/-! ## Sets of numbers that are graphs of plane codes -/

/-- The set of numbers is the graph of a plane code: closed under change of the pairs of
naturals representing the two integers, and bounded at each level. -/
def Shaped (A : Set ℕ) : Prop :=
  (∀ m a b p q a' b' p' q' : ℕ, a + b' = a' + b → p + q' = p' + q →
    Nat.pair m (Nat.pair (Nat.pair a b) (Nat.pair p q)) ∈ A →
    Nat.pair m (Nat.pair (Nat.pair a' b') (Nat.pair p' q')) ∈ A) ∧
  ∀ m : ℕ, ∃ K : ℕ, ∀ a b p q : ℕ, Nat.pair m (Nat.pair (Nat.pair a b) (Nat.pair p q)) ∈ A →
    a ≤ b + K ∧ b ≤ a + K ∧ p ≤ q + K ∧ q ≤ p + K

theorem mem_flat2_planeGraph {e : PlaneCode} {m a b p q : ℕ} :
    Nat.pair m (Nat.pair (Nat.pair a b) (Nat.pair p q)) ∈ flat2 (planeGraph e) ↔
      ((a : ℤ) - b, (p : ℤ) - q) ∈ e m :=
  pair_mem_flat2

theorem shaped_flat2 (e : PlaneCode) : Shaped (flat2 (planeGraph e)) := by
  refine ⟨fun m a b p q a' b' p' q' h1 h2 h => ?_, fun m => ?_⟩
  · rw [mem_flat2_planeGraph] at h ⊢
    have e1 : (a' : ℤ) - b' = a - b := by omega
    have e2 : (p' : ℤ) - q' = p - q := by omega
    rwa [e1, e2]
  · refine ⟨(e m).sup (fun jk => jk.1.natAbs + jk.2.natAbs), fun a b p q h => ?_⟩
    rw [mem_flat2_planeGraph] at h
    have hle := Finset.le_sup (f := fun jk : ℤ × ℤ => jk.1.natAbs + jk.2.natAbs) h
    simp only at hle
    omega

/-- The level-`m` cells of a set of numbers, by the canonical representatives. -/
def cellsAt (A : Set ℕ) (m : ℕ) : Set (ℤ × ℤ) :=
  {jk | Nat.pair m (Nat.pair (Nat.pair jk.1.toNat (-jk.1).toNat)
    (Nat.pair jk.2.toNat (-jk.2).toNat)) ∈ A}

theorem cellsAt_finite {A : Set ℕ} (hA : Shaped A) (m : ℕ) : (cellsAt A m).Finite := by
  obtain ⟨K, hK⟩ := hA.2 m
  refine ((Set.finite_Icc (-(K : ℤ)) K).prod (Set.finite_Icc (-(K : ℤ)) K)).subset
    fun jk hjk => ?_
  have := hK _ _ _ _ hjk
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

/-- The plane code of a set of numbers (its cells, when there are finitely many at each level). -/
def codeOf (A : Set ℕ) : PlaneCode := fun m => by
  classical exact if h : (cellsAt A m).Finite then h.toFinset else ∅

theorem mem_codeOf {A : Set ℕ} (hA : Shaped A) {m : ℕ} {jk : ℤ × ℤ} :
    jk ∈ codeOf A m ↔ Nat.pair m (Nat.pair (Nat.pair jk.1.toNat (-jk.1).toNat)
      (Nat.pair jk.2.toNat (-jk.2).toNat)) ∈ A := by
  simp only [codeOf, dif_pos (cellsAt_finite hA m), Set.Finite.mem_toFinset]
  rfl

theorem sub_mem_codeOf {A : Set ℕ} (hA : Shaped A) {m a b p q : ℕ} :
    ((a : ℤ) - b, (p : ℤ) - q) ∈ codeOf A m ↔
      Nat.pair m (Nat.pair (Nat.pair a b) (Nat.pair p q)) ∈ A := by
  rw [mem_codeOf hA]
  constructor
  · exact hA.1 _ _ _ _ _ _ _ _ _ (by omega) (by omega)
  · exact hA.1 _ _ _ _ _ _ _ _ _ (by omega) (by omega)

theorem flat2_planeGraph_codeOf {A : Set ℕ} (hA : Shaped A) :
    flat2 (planeGraph (codeOf A)) = A := by
  ext x
  obtain ⟨m, a, b, p, q, rfl⟩ : ∃ m a b p q : ℕ,
      x = Nat.pair m (Nat.pair (Nat.pair a b) (Nat.pair p q)) :=
    ⟨x.unpair.1, x.unpair.2.unpair.1.unpair.1, x.unpair.2.unpair.1.unpair.2,
      x.unpair.2.unpair.2.unpair.1, x.unpair.2.unpair.2.unpair.2, by simp only [Nat.pair_unpair]⟩
  rw [mem_flat2_planeGraph, sub_mem_codeOf hA]

/-! ## Exponents in numbers -/

/-- Exponent `r` in numbers: at each level `m ≥ 1` the canonical representatives of the cells
lie in a finite set of at most `2^{rm}` numbers. -/
def ExpB (r : ℚ) (A : Set ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ F : Finset ℕ, F.card ^ r.den ≤ 2 ^ (r.num.toNat * m) ∧
    ∀ a b p q : ℕ, Nat.pair m (Nat.pair (Nat.pair a b) (Nat.pair p q)) ∈ A → a * b = 0 →
      p * q = 0 → Nat.pair (Nat.pair a b) (Nat.pair p q) ∈ F

theorem natCast_le_two_rpow_iff {r : ℚ} (hr : 0 < r) (c m : ℕ) :
    (c : ℝ) ≤ (2 : ℝ) ^ ((r : ℝ) * m) ↔ c ^ r.den ≤ 2 ^ (r.num.toNat * m) := by
  have hnum : ((r.num.toNat : ℕ) : ℝ) = (r : ℝ) * r.den := by
    have h1 : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hr).le
    have h2 : ((r.num : ℤ) : ℝ) = (r : ℝ) * r.den := by
      have := Rat.mul_den_eq_num r
      exact_mod_cast this.symm
    rw [← h2, ← h1]
    rfl
  have hpow : ((2 : ℝ) ^ ((r : ℝ) * m)) ^ r.den = (2 : ℝ) ^ (r.num.toNat * m) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((r : ℝ) * m)), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) (r.num.toNat * m)]
    congr 1
    push_cast
    rw [hnum]
    ring
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg c) (by positivity) r.den_ne_zero, hpow,
    ← Nat.cast_le (α := ℝ)]
  push_cast
  rfl

theorem toNat_of_mul_eq_zero {a b : ℕ} (h : a * b = 0) :
    ((a : ℤ) - b).toNat = a ∧ (-((a : ℤ) - b)).toNat = b := by
  rcases Nat.mul_eq_zero.mp h with rfl | rfl <;> omega

theorem toNat_mul_toNat_neg (j : ℤ) : j.toNat * (-j).toNat = 0 := by
  rcases le_total j 0 with h | h
  · rw [Int.toNat_of_nonpos h, zero_mul]
  · rw [Int.toNat_of_nonpos (show -j ≤ 0 by omega), mul_zero]

theorem expB_flat2 {r : ℚ} (hr : 0 < r) {e : PlaneCode} (he : HasExponent e r) :
    ExpB r (flat2 (planeGraph e)) := by
  intro m hm
  refine ⟨(e m).image (fun jk : ℤ × ℤ => Nat.pair (Nat.pair jk.1.toNat (-jk.1).toNat)
    (Nat.pair jk.2.toNat (-jk.2).toNat)), ?_, fun a b p q h hab hpq => ?_⟩
  · exact (natCast_le_two_rpow_iff hr _ m).mp
      ((Nat.cast_le.mpr Finset.card_image_le).trans (he m hm))
  · rw [mem_flat2_planeGraph] at h
    refine Finset.mem_image.mpr ⟨_, h, ?_⟩
    obtain ⟨e1, e2⟩ := toNat_of_mul_eq_zero hab
    obtain ⟨e3, e4⟩ := toNat_of_mul_eq_zero hpq
    simp only [e1, e2, e3, e4]

theorem hasExponent_codeOf {r : ℚ} (hr : 0 < r) {A : Set ℕ} (hA : Shaped A) (hB : ExpB r A) :
    HasExponent (codeOf A) r := by
  intro m hm
  obtain ⟨F, hF, hFA⟩ := hB m hm
  have hcard : (codeOf A m).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun jk : ℤ × ℤ => Nat.pair (Nat.pair jk.1.toNat
      (-jk.1).toNat) (Nat.pair jk.2.toNat (-jk.2).toNat)) ?_ ?_
    · intro jk hjk
      exact hFA _ _ _ _ ((mem_codeOf hA).mp hjk) (toNat_mul_toNat_neg _) (toNat_mul_toNat_neg _)
    · intro jk _ jk' _ h
      simp only [Nat.pair_eq_pair] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact Prod.ext (by omega) (by omega)
  exact (natCast_le_two_rpow_iff hr _ m).mpr ((Nat.pow_le_pow_left hcard _).trans hF)

/-! ## Covering in numbers -/

theorem dy_lt_natCast (n : ℕ) (t : ℕ × ℕ × ℕ) : dy t < n ↔ t.1 < n * 2 ^ t.2.2 + t.2.1 := by
  unfold dy
  rw [div_lt_iff₀ (by positivity), ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith

theorem dy_lt_neg_natCast (n : ℕ) (t : ℕ × ℕ × ℕ) :
    dy t < -(n : ℝ) ↔ t.1 + n * 2 ^ t.2.2 < t.2.1 := by
  unfold dy
  rw [div_lt_iff₀ (by positivity), ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith

/-- `-n ≤ x ≤ n`, read from the numbers of the cut of `x`. -/
def natBox (n : ℕ) (U : Set ℕ) : Prop :=
  (∀ a b k : ℕ, Nat.pair a (Nat.pair b k) ∈ U → a < n * 2 ^ k + b) ∧
  (∀ a b k : ℕ, a + n * 2 ^ k < b → Nat.pair a (Nat.pair b k) ∈ U)

theorem natBox_flat_cut (n : ℕ) (x : ℝ) : natBox n (flat (cut x)) ↔ -(n : ℝ) ≤ x ∧ x ≤ n := by
  have h1 : (∀ a b k : ℕ, Nat.pair a (Nat.pair b k) ∈ flat (cut x) → a < n * 2 ^ k + b) ↔
      cut x ⊆ cut n := by
    constructor
    · rintro h ⟨a, b, k⟩ ht
      exact (dy_lt_natCast n _).mpr (h a b k (pair_mem_flat.mpr ht))
    · intro h a b k ht
      exact (dy_lt_natCast n (a, b, k)).mp (h (pair_mem_flat.mp ht))
  have h2 : (∀ a b k : ℕ, a + n * 2 ^ k < b → Nat.pair a (Nat.pair b k) ∈ flat (cut x)) ↔
      cut (-(n : ℝ)) ⊆ cut x := by
    constructor
    · rintro h ⟨a, b, k⟩ ht
      exact pair_mem_flat.mp (h a b k ((dy_lt_neg_natCast n _).mp ht))
    · intro h a b k ht
      exact pair_mem_flat.mpr (h ((dy_lt_neg_natCast n (a, b, k)).mpr ht))
  rw [natBox, h1, h2, cut_subset_cut, cut_subset_cut, and_comm]

/-- `x ∈ cell1 k (a - b)`, read from the numbers of the cut of `x`. -/
def cellP (k a b : ℕ) (U : Set ℕ) : Prop :=
  (∀ a' b' k' : ℕ, a' * 2 ^ k + b * 2 ^ k' < a * 2 ^ k' + b' * 2 ^ k →
    Nat.pair a' (Nat.pair b' k') ∈ U) ∧
  (∀ a' b' k' : ℕ, Nat.pair a' (Nat.pair b' k') ∈ U →
    a' * 2 ^ k + b * 2 ^ k' < (a + 1) * 2 ^ k' + b' * 2 ^ k)

theorem cellP_flat_cut (k a b : ℕ) (x : ℝ) :
    cellP k a b (flat (cut x)) ↔ x ∈ cell1 k ((a : ℤ) - b) := by
  have h1 : (∀ a' b' k' : ℕ, a' * 2 ^ k + b * 2 ^ k' < a * 2 ^ k' + b' * 2 ^ k →
      Nat.pair a' (Nat.pair b' k') ∈ flat (cut x)) ↔ cut (dy (a, b, k)) ⊆ cut x := by
    constructor
    · rintro h ⟨a', b', k'⟩ ht
      exact pair_mem_flat.mp (h a' b' k' ((dy_lt_iff _ _).mp ht))
    · intro h a' b' k' ht
      exact pair_mem_flat.mpr (h ((dy_lt_iff (a', b', k') (a, b, k)).mpr ht))
  have h2 : (∀ a' b' k' : ℕ, Nat.pair a' (Nat.pair b' k') ∈ flat (cut x) →
      a' * 2 ^ k + b * 2 ^ k' < (a + 1) * 2 ^ k' + b' * 2 ^ k) ↔
      cut x ⊆ cut (dy (a + 1, b, k)) := by
    constructor
    · rintro h ⟨a', b', k'⟩ ht
      exact (dy_lt_iff _ _).mpr (h a' b' k' (pair_mem_flat.mpr ht))
    · intro h a' b' k' ht
      exact (dy_lt_iff (a', b', k') (a + 1, b, k)).mp (h (pair_mem_flat.mp ht))
  rw [cellP, h1, h2, cut_subset_cut, cut_subset_cut, cell1, Set.mem_Icc]
  have e1 : dy (a, b, k) = (((a : ℤ) - b : ℤ) : ℝ) / 2 ^ k := by
    simp only [dy, Int.cast_sub, Int.cast_natCast]
  have e2 : dy (a + 1, b, k) = ((((a : ℤ) - b : ℤ) : ℝ) + 1) / 2 ^ k := by
    simp only [dy, Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    ring
  rw [e1, e2]

/-- Coded points of the box lie in cells of the numbers of infinitely many levels. -/
def coverP (n : ℕ) (A U V : Set ℕ) : Prop :=
  natBox n U → natBox n V → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ ∃ a b p q : ℕ,
    Nat.pair m (Nat.pair (Nat.pair a b) (Nat.pair p q)) ∈ A ∧ cellP m a b U ∧ cellP m p q V

/-- Every coded point (a pair of members of `N`) of `c` satisfies `coverP`. -/
def CoversZ (N : Set ZFSet.{u}) (c : ZFSet.{u}) (n : ℕ) (A : Set ℕ) : Prop :=
  ∀ z ∈ c, ∀ u ∈ N, ∀ v ∈ N, z = ZFSet.pair u v → coverP n A (rd ℕ u) (rd ℕ v)

variable {N : Set ZFSet.{u}} [TransitiveModel N]

theorem coversZ_iff {Y : Set (ℝ × ℝ)} (hY : Set2In N Y) (n : ℕ) (e : PlaneCode) :
    CoversZ N (codeSet2.{u} Y) n (flat2 (planeGraph e)) ↔
      Y ∩ (Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n) ⊆ limsupSet cell2 e := by
  constructor
  · rintro h p ⟨hp, h1, h2⟩ M
    obtain ⟨hx, hy⟩ := hY.fst_mem hp
    have hc := h (planeCode p) (planeCode_mem_codeSet2.mpr hp) _ hx _ hy rfl
    unfold coverP at hc
    rw [rd_realCode, rd_realCode, natBox_flat_cut, natBox_flat_cut] at hc
    obtain ⟨m, hm, a, b, p', q', hA, hu, hv⟩ := hc h1 h2 M
    rw [cellP_flat_cut] at hu hv
    exact ⟨m, hm, _, mem_flat2_planeGraph.mp hA, hu, hv⟩
  · rintro h z hz u - v - rfl hu hv M
    obtain ⟨p, hp, hpz⟩ := mem_codeSet2.mp hz
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hpz
    rw [rd_realCode, natBox_flat_cut] at hu hv
    obtain ⟨m, hm, jk, hjk, hpj⟩ := h ⟨hp, hu, hv⟩ M
    refine ⟨m, hm, jk.1.toNat, (-jk.1).toNat, jk.2.toNat, (-jk.2).toNat, ?_, ?_, ?_⟩
    · rw [mem_flat2_planeGraph, Int.toNat_sub_toNat_neg, Int.toNat_sub_toNat_neg]
      exact hjk
    · rw [rd_realCode, cellP_flat_cut, Int.toNat_sub_toNat_neg]
      exact hpj.1
    · rw [rd_realCode, cellP_flat_cut, Int.toNat_sub_toNat_neg]
      exact hpj.2

theorem st_rd_of_subset {x : ZFSet.{u}} (hx : x ⊆ ZFSet.omega) : st.{u} (rd ℕ x) = x := by
  ext y
  rw [mem_st]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hy
    refine ⟨de ℕ y, ?_, (en_de (hx hy)).symm⟩
    show en (de ℕ y) ∈ x
    rwa [en_de (hx hy)]

/-- **Good codes in numbers.** -/
theorem goodCode_iff {Y : Set (ℝ × ℝ)} (hY : Set2In N Y) {r : ℚ} (hr : 0 < r)
    (i g : ZFSet.{u}) :
    GoodCode.{u} Y r i g ↔ g ⊆ ZFSet.omega ∧ Shaped (rd ℕ g) ∧ ExpB r (rd ℕ g) ∧
      CoversZ N (codeSet2.{u} Y) (nt i) (rd ℕ g) := by
  constructor
  · rintro ⟨e, rfl, he, hc⟩
    rw [rd_st_flat2]
    exact ⟨st_subset _, shaped_flat2 e, expB_flat2 hr he, (coversZ_iff hY _ e).mpr hc⟩
  · rintro ⟨hsub, hA, hB, hC⟩
    have hgr := flat2_planeGraph_codeOf hA
    refine ⟨codeOf (rd ℕ g), ?_, hasExponent_codeOf hr hA hB, ?_⟩
    · rw [← st_flat2, hgr, st_rd_of_subset hsub]
    · rw [← hgr] at hC
      exact (coversZ_iff hY _ _).mp hC

/-! ## Definability -/

theorem definable_shaped (i : ℕ) : DefinablePred N (fun ρ => Shaped (rd ℕ (ρ i))) := by
  unfold Shaped
  rdef [Term.natPair]

theorem definable_expB (r : ℚ) (i : ℕ) : DefinablePred N (fun ρ => ExpB r (rd ℕ (ρ i))) := by
  unfold ExpB
  rdef [Term.natPair, Term.finCard]

theorem definable_coverP : DefinablePred N (fun ρ =>
    coverP (de ℕ (ρ 3)) (rd ℕ (ρ 4)) (rd ℕ (ρ 1)) (rd ℕ (ρ 0))) := by
  unfold coverP natBox cellP
  rdef [Term.natPair]

theorem definable_coversZ {c : ZFSet.{u}} (hc : c ∈ N) :
    DefinablePred N (fun ρ => CoversZ N c (de ℕ (ρ 0)) (rd ℕ (ρ 1))) := by
  have h := definable_coverP (N := N)
  unfold CoversZ
  zfdef [h]

/-- **The input of the internal selector is definable.** -/
theorem definable_goodCode {Y : Set (ℝ × ℝ)} (hY : Set2In N Y) (b : ℚ) (hb : 0 < b) :
    Definable2 N (GoodCode.{u} Y b) := by
  have hc : codeSet2.{u} Y ∈ N := hY
  have h1 : DefinablePred N (fun ρ => ρ 1 ⊆ ZFSet.omega) :=
    DefinablePred.subset' (DefTerm.var 1) (DefTerm.const TransitiveModel.omega_mem)
  have h := h1.and ((definable_shaped 1).and ((definable_expB b 1).and (definable_coversZ hc)))
  exact h.of_iff fun ρ _ => (goodCode_iff hY hb (ρ 0) (ρ 1)).symm

/-- **Countable stability of the internal dimension** for a set of the plane of `N`. -/
theorem codeDim2In_le_of_bounded_parts {Y : Set (ℝ × ℝ)} {d : ENNReal} (hY : Set2In N Y)
    (h : ∀ n : ℕ, codeDim2In N (Y ∩ (Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n)) ≤ d) :
    codeDim2In N Y ≤ d :=
  codeDim2In_le_of_bounded_parts_of_definable (fun b hb => definable_goodCode hY b hb) h

end

end E1154.CTM
