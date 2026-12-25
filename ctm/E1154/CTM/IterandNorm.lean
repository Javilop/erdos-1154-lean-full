import E1154.Norm
import E1154.CTM.IterandTree

/-!
# The capped norm of the paper

The norm of the paper on a family `A` of options of level `k` (sets of at most `2^{B_k}` words of
length `N_k`) is `log₂ wd_k(A) / B_k`, where `wd_k(A)` is the least size of a set of words not
contained in any option of `A` (`Erdos1154.wd`, core `Norm.lean`). The forcing needs a norm that
tends to infinity and loses at most one under halving; we use

  `nor_k(A) = max {j ≤ c_k : 2^{(j-1) B_k} ≤ wd_k(A)^j}`,  `c_k = ⌊√B_k⌋`,

so that `nor_k(A) ≥ j` says `log₂ wd_k(A) ≥ (1 - 1/j) B_k` for `j ≤ c_k`. Thus "`nor` tends to
infinity uniformly on a tree" is the paper's condition `liminf log₂ wd / B_k ≥ 1`. Halving
(`capNor_split`) uses `wd(A ∪ B) ≤ wd(A) + wd(B)` and `c_k (c_k - 1) ≤ B_k`.

Options are given by codes `enc S` for an injective `enc : Finset ℕ → ℕ` (in the application,
topology-by-example's `FilterMiller.code`); a family of codes `A` stands for the options whose
codes lie in `A`.

Search record (25 Dec 2026): `Nat.findGreatest` (Mathlib) is the bounded maximum; the width `wd`
and its monotonicity and value on all options come from core `E1154/Norm.lean`. No capped norm
of this kind exists in Mathlib or topology-by-example@bc1c08a (`FiniteNorm.Norm` is a norm on
good families, `CreatureQSet` uses creatures).
-/

open Finset Erdos1154

namespace E1154.CTM.Iterand

/-! ### The capped logarithm -/

/-- `2^{(j-1)B} ≤ w^j`, i.e. `log₂ w ≥ (1 - 1/j) B`. -/
def CapP (B w j : ℕ) : Prop := 2 ^ ((j - 1) * B) ≤ w ^ j

instance (B w : ℕ) : DecidablePred (CapP B w) := fun _ ↦ Nat.decLe _ _

/-- The capped norm of a width `w`. -/
def capNor (c B w : ℕ) : ℕ := Nat.findGreatest (CapP B w) c

theorem capP_zero (B w : ℕ) : CapP B w 0 := by simp [CapP]

theorem capP_of_succ {B w j : ℕ} (h : CapP B w (j + 1)) : CapP B w j := by
  rcases j with _ | j
  · exact capP_zero B w
  · unfold CapP at h ⊢
    simp only [Nat.add_sub_cancel] at h ⊢
    -- `(w^(j+1))^(j+2) = (w^(j+2))^(j+1) ≥ 2^((j+1) B (j+1)) ≥ (2^(j B))^(j+2)`
    have h1 : (2 ^ (j * B)) ^ (j + 2) ≤ (w ^ (j + 1)) ^ (j + 2) := by
      calc (2 ^ (j * B)) ^ (j + 2) = 2 ^ (j * B * (j + 2)) := (Nat.pow_mul _ _ _).symm
        _ ≤ 2 ^ ((j + 1) * B * (j + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
        _ = (2 ^ ((j + 1) * B)) ^ (j + 1) := Nat.pow_mul _ _ _
        _ ≤ (w ^ (j + 1 + 1)) ^ (j + 1) := Nat.pow_le_pow_left h _
        _ = (w ^ (j + 1)) ^ (j + 2) := by rw [← Nat.pow_mul, ← Nat.pow_mul]; ring_nf
    exact (Nat.pow_le_pow_iff_left (by omega)).mp h1

theorem capP_mono {B w j j' : ℕ} (h : CapP B w j') (hj : j ≤ j') : CapP B w j := by
  induction j', hj using Nat.le_induction with
  | base => exact h
  | succ j' _ ih => exact ih (capP_of_succ h) |> fun h ↦ h

theorem le_capNor_iff {c B w j : ℕ} : j ≤ capNor c B w ↔ j ≤ c ∧ CapP B w j := by
  constructor
  · intro h
    refine ⟨h.trans (Nat.findGreatest_le c), capP_mono ?_ h⟩
    exact Nat.findGreatest_spec (P := CapP B w) (m := 0) (Nat.zero_le c) (capP_zero B w)
  · exact fun ⟨hc, hj⟩ ↦ Nat.le_findGreatest hc hj

theorem capNor_le (c B w : ℕ) : capNor c B w ≤ c := Nat.findGreatest_le c

theorem capNor_mono {c B w w' : ℕ} (h : w ≤ w') : capNor c B w ≤ capNor c B w' :=
  Nat.findGreatest_mono_left (fun j hj ↦ hj.trans (Nat.pow_le_pow_left h j)) c

theorem capNor_zero {c B : ℕ} : capNor c B 0 = 0 := by
  by_contra h
  have h1 : 1 ≤ capNor c B 0 := Nat.one_le_iff_ne_zero.mpr h
  have := (le_capNor_iff.mp h1).2
  simp [CapP] at this

theorem capNor_le_one {c B w : ℕ} (hB : 1 ≤ B) (hw : w ≤ 1) : capNor c B w ≤ 1 := by
  by_contra h
  have h2 := (le_capNor_iff.mp (show 2 ≤ capNor c B w by omega)).2
  unfold CapP at h2
  have : w ^ 2 ≤ 1 := by
    calc w ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hw 2
      _ = 1 := by norm_num
  have : 2 ≤ 2 ^ ((2 - 1) * B) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((2 - 1) * B) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem capNor_of_large {c B w : ℕ} (hw : 2 ^ B < w) : capNor c B w = c := by
  refine le_antisymm (capNor_le c B w) (le_capNor_iff.mpr ⟨le_rfl, ?_⟩)
  unfold CapP
  calc 2 ^ ((c - 1) * B) ≤ 2 ^ (B * c) := Nat.pow_le_pow_right (by norm_num)
        (by rw [Nat.mul_comm B c]; exact Nat.mul_le_mul_right B (Nat.sub_le c 1))
    _ = (2 ^ B) ^ c := Nat.pow_mul _ _ _
    _ ≤ w ^ c := Nat.pow_le_pow_left hw.le c

/-- The arithmetic of halving: if `W ≤ a + b`, `2^{mB} ≤ W^{m+1}` and `b^m < 2^{(m-1)B}`, then
`2^{(m-1)B} ≤ a^m`, provided `m (m+1) ≤ B`. -/
theorem split_arith {B m W a b : ℕ} (hm : 1 ≤ m) (hB : m * (m + 1) ≤ B) (hW : W ≤ a + b)
    (hWJ : 2 ^ (m * B) ≤ W ^ (m + 1)) (hb : b ^ m < 2 ^ ((m - 1) * B)) :
    2 ^ ((m - 1) * B) ≤ a ^ m := by
  by_contra ha
  push Not at ha
  set Y := 2 ^ ((m - 1) * B)
  -- `max a b ^ m < Y`, so `W^m ≤ (2 max a b)^m < 2^m Y`
  have hmax : (max a b) ^ m < Y := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact hb
    · rw [max_eq_left h]; exact ha
  have hWm : W ^ m < 2 ^ m * Y := by
    calc W ^ m ≤ (2 * max a b) ^ m :=
          Nat.pow_le_pow_left (hW.trans (by omega)) m
      _ = 2 ^ m * (max a b) ^ m := Nat.mul_pow _ _ _
      _ < 2 ^ m * Y := Nat.mul_lt_mul_of_pos_left hmax (by positivity)
  have hY : 2 ^ m * Y = 2 ^ (m + (m - 1) * B) := by rw [Nat.pow_add]
  rw [hY] at hWm
  -- raise both bounds to the power `m (m + 1)`
  have h1 : 2 ^ (m * B * m) ≤ W ^ ((m + 1) * m) := by
    calc 2 ^ (m * B * m) = (2 ^ (m * B)) ^ m := Nat.pow_mul _ _ _
      _ ≤ (W ^ (m + 1)) ^ m := Nat.pow_le_pow_left hWJ m
      _ = W ^ ((m + 1) * m) := (Nat.pow_mul _ _ _).symm
  have h2 : W ^ ((m + 1) * m) < 2 ^ ((m + (m - 1) * B) * (m + 1)) := by
    calc W ^ ((m + 1) * m) = (W ^ m) ^ (m + 1) := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ < (2 ^ (m + (m - 1) * B)) ^ (m + 1) := Nat.pow_lt_pow_left hWm (by omega)
      _ = 2 ^ ((m + (m - 1) * B) * (m + 1)) := (Nat.pow_mul _ _ _).symm
  have h3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (h1.trans_lt h2)
  -- `m² B < m (m+1) + (m² - 1) B`, i.e. `B < m (m + 1)`
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h3
  nlinarith

/-- **Halving.** -/
theorem capNor_split {c B W a b n m : ℕ} (hc : c * c ≤ B) (hW : W ≤ a + b) (hnm : n ≤ m)
    (hJ : m + 1 ≤ capNor c B W) (hb : capNor c B b < n) : m ≤ capNor c B a := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  obtain ⟨hmc, hWJ⟩ := le_capNor_iff.mp hJ
  refine le_capNor_iff.mpr ⟨by omega, ?_⟩
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · omega
    · exact h
  have hbm : ¬ CapP B b m := fun h ↦ by
    have := (le_capNor_iff (c := c)).mpr ⟨by omega, capP_mono h hnm⟩
    omega
  unfold CapP at hbm hWJ ⊢
  push Not at hbm
  simp only [Nat.add_sub_cancel] at hWJ
  refine split_arith hm ?_ hW hWJ hbm
  nlinarith

/-! ### The instance -/

section Instance

variable (enc : Finset ℕ → ℕ) (henc : Function.Injective enc)

/-- The cap `⌊√B_k⌋`. -/
def capK (k : ℕ) : ℕ := Nat.sqrt (Bk k)

/-- The options of level `k` whose codes lie in `A`. -/
noncomputable def optsIn (k : ℕ) (A : Finset ℕ) : Finset (Finset ℕ) :=
  (allOpts k).filter fun S ↦ enc S ∈ A

/-- The norm of a family of codes. -/
noncomputable def paperNor (k : ℕ) (A : Finset ℕ) : ℕ :=
  capNor (capK k) (Bk k) (wd k (optsIn enc k A))

theorem optsIn_subset (k : ℕ) (A : Finset ℕ) : optsIn enc k A ⊆ allOpts k := filter_subset _ _

theorem boundedIn_optsIn (k : ℕ) (A : Finset ℕ) : BoundedIn (words k) (optsIn enc k A) :=
  boundedIn_opts fun _ hS ↦ (mem_filter.mp (mem_filter.mp hS).1).2

/-- The width is subadditive on bounded families. -/
theorem wdU_union_le {W : Type*} [DecidableEq W] {U : Finset W} {F G : Finset (Finset W)}
    (hF : BoundedIn U F) (hG : BoundedIn U G) : wdU U (F ∪ G) ≤ wdU U F + wdU U G := by
  obtain ⟨D, hD, hDc, hDm⟩ := hF.witness
  obtain ⟨E, hE, hEc, hEm⟩ := hG.witness
  have hm : Miss (F ∪ G) (D ∪ E) := fun S hS hsub ↦ by
    rcases mem_union.mp hS with h | h
    · exact hDm S h (subset_union_left.trans hsub)
    · exact hEm S h (subset_union_right.trans hsub)
  calc wdU U (F ∪ G) ≤ (D ∪ E).card := wdU_le (union_subset hD hE) hm
    _ ≤ D.card + E.card := card_union_le _ _
    _ = _ := by rw [hDc, hEc]

theorem one_le_Bk (k : ℕ) : 1 ≤ Bk k := Bk_pos k

/-- The paper's capped norm. -/
noncomputable def paperNorm : CappedNorm where
  opts k := (allOpts k).image enc
  nor := paperNor enc
  cap := capK
  nor_le_cap k A := capNor_le _ _ _
  nor_mono k A B h := capNor_mono (wdU_mono (boundedIn_optsIn enc k B)
    (fun S hS ↦ mem_filter.mpr ⟨(mem_filter.mp hS).1, h (mem_filter.mp hS).2⟩))
  nor_empty k := by
    unfold paperNor
    have : optsIn enc k ∅ = ∅ := by
      ext S
      simp [optsIn]
    rw [this, wd, wdU_empty, capNor_zero]
  nor_opts k := by
    unfold paperNor
    have : optsIn enc k ((allOpts k).image enc) = allOpts k :=
      filter_true_of_mem fun S hS ↦ mem_image_of_mem enc hS
    rw [this, wd_allOpts]
    exact capNor_of_large (Nat.lt_succ_self _)
  cap_unbounded n := ⟨n * n, fun k hk ↦ Nat.le_sqrt.mpr (hk.trans (le_Bk k))⟩
  split k A B n m hnm hJ hb := by
    unfold paperNor at hJ hb ⊢
    refine capNor_split (Nat.sqrt_le (Bk k)) ?_ hnm hJ hb
    have : optsIn enc k (A ∪ B) = optsIn enc k A ∪ optsIn enc k B := by
      unfold optsIn
      rw [← filter_or]
      simp only [mem_union]
    rw [this]
    exact wdU_union_le (boundedIn_optsIn enc k A) (boundedIn_optsIn enc k B)
  nor_singleton k o := by
    unfold paperNor
    refine capNor_le_one (one_le_Bk k) ?_
    -- the family has at most one option, and a single option misses one word
    by_cases h : ∃ S ∈ allOpts k, enc S = o
    · obtain ⟨S, hS, rfl⟩ := h
      have hF : optsIn enc k {enc S} = {S} := by
        ext T
        simp only [optsIn, mem_filter, mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ henc h, fun h ↦ by subst h; exact ⟨hS, rfl⟩⟩
      rw [hF]
      have hSc : S.card < (words k).card := by
        have := (mem_filter.mp hS).2
        have := two_Bk_lt_words k
        omega
      obtain ⟨x, hx, hxS⟩ : ∃ x ∈ words k, x ∉ S := by
        by_contra hc
        push Not at hc
        exact absurd (card_le_card hc) (not_le.mpr hSc)
      calc wd k {S} ≤ ({x} : Finset ℕ).card :=
            wdU_le (singleton_subset_iff.mpr hx) fun T hT hsub ↦ by
              rw [mem_singleton.mp hT] at hsub
              exact hxS (singleton_subset_iff.mp hsub)
        _ = 1 := card_singleton x
    · push Not at h
      have hF : optsIn enc k {o} = ∅ := by
        ext T
        simp only [optsIn, mem_filter, mem_singleton, Finset.notMem_empty, iff_false, not_and]
        exact fun hT h' ↦ h T hT h'
      rw [hF]
      simp [wd, wdU_empty]
  opts_nonempty k := ⟨enc ∅, mem_image_of_mem enc (mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩)⟩

end Instance

section Arith

/-! ### Arithmetic forms

The options and the norm in a form in which every quantifier ranges over numbers or finite sets.
Here `dec` is an inverse of the encoding `enc`. -/

variable (enc : Finset ℕ → ℕ) (henc : Function.Injective enc) (dec : ℕ → Finset ℕ)

theorem mem_allOpts_iff {k : ℕ} {S : Finset ℕ} :
    S ∈ allOpts k ↔ (∀ a ∈ S, a < 2 ^ Nk k) ∧ S.card ≤ 2 ^ Bk k := by
  simp [allOpts, words, Finset.subset_iff]

theorem mem_paperOpts_iff (hde : ∀ S, dec (enc S) = S) (hed : ∀ m, enc (dec m) = m) {k m : ℕ} :
    m ∈ (paperNorm enc henc).opts k ↔ dec m ∈ allOpts k := by
  change m ∈ (allOpts k).image enc ↔ _
  constructor
  · intro h
    obtain ⟨S, hS, rfl⟩ := mem_image.mp h
    rwa [hde]
  · exact fun h ↦ mem_image.mpr ⟨_, h, hed m⟩

/-- The norm in arithmetic form. -/
theorem le_paperNor_iff (hde : ∀ S, dec (enc S) = S) (hed : ∀ m, enc (dec m) = m)
    {k n : ℕ} {F : Finset ℕ} :
    n ≤ (paperNorm enc henc).nor k F ↔ n * n ≤ Bk k ∧ ∀ D : Finset ℕ, (∀ a ∈ D, a < 2 ^ Nk k) →
      (∀ m ∈ F, dec m ∈ allOpts k → ¬ D ⊆ dec m) → 2 ^ ((n - 1) * Bk k) ≤ D.card ^ n := by
  change n ≤ paperNor enc k F ↔ _
  have hmiss (D : Finset ℕ) : Miss (optsIn enc k F) D ↔
      ∀ m ∈ F, dec m ∈ allOpts k → ¬ D ⊆ dec m := by
    constructor
    · intro h m hm hS
      exact h _ (mem_filter.mpr ⟨hS, by rwa [hed]⟩)
    · intro h S hS
      obtain ⟨hS, hF⟩ := mem_filter.mp hS
      have := h _ hF (by rwa [hde])
      rwa [hde] at this
  have hwords (D : Finset ℕ) : D ⊆ words k ↔ ∀ a ∈ D, a < 2 ^ Nk k := by
    simp [words, Finset.subset_iff]
  unfold paperNor
  rw [le_capNor_iff, capK, Nat.le_sqrt]
  refine and_congr_right fun _ ↦ ⟨fun h D hD hm ↦ ?_, fun h ↦ ?_⟩
  · exact h.trans (Nat.pow_le_pow_left (wdU_le ((hwords D).mpr hD) ((hmiss D).mpr hm)) n)
  · obtain ⟨D, hD, hDc, hDm⟩ := (boundedIn_optsIn enc k F).witness
    have := h D ((hwords D).mp hD) ((hmiss D).mp hDm)
    rwa [hDc] at this

end Arith

end E1154.CTM.Iterand
