import Mathlib
import E1154.Codes
import E1154.FiniteCore

/-!
# The norm of §3 relative to the finite universe of words

At level `k` a word is a binary sequence of length `N_k`, coded as a natural
`< 2^{N_k}`. The norm of a family `𝒜` of options is the least size of a set `D`
of *words* with `D ⊄ S` for all `S ∈ 𝒜`. The restriction `D ⊆ words` is
essential: over the infinite type `ℕ` every finite family has norm `≤ 1`.
-/

open Finset

namespace E1154

open Erdos1154

noncomputable section

variable {W : Type*} [DecidableEq W] {U : Finset W} {F G : Finset (Finset W)} {D : Finset W}

/-- Norm relative to the universe `U`. -/
def wdU (U : Finset W) (F : Finset (Finset W)) : ℕ :=
  sInf {n : ℕ | ∃ D ⊆ U, D.card = n ∧ Miss F D}

/-- A witness inside the universe exists. -/
def BoundedIn (U : Finset W) (F : Finset (Finset W)) : Prop := ∃ D ⊆ U, Miss F D

theorem wdU_le (hD : D ⊆ U) (h : Miss F D) : wdU U F ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl, h⟩

theorem BoundedIn.witness (h : BoundedIn U F) :
    ∃ D ⊆ U, D.card = wdU U F ∧ Miss F D := by
  obtain ⟨D, hD, hm⟩ := h
  have hne : {n : ℕ | ∃ D ⊆ U, D.card = n ∧ Miss F D}.Nonempty := ⟨_, D, hD, rfl, hm⟩
  obtain ⟨E, hE, he, hm'⟩ := Nat.sInf_mem hne
  exact ⟨E, hE, he, hm'⟩

theorem BoundedIn.mono (h : BoundedIn U F) (hGF : G ⊆ F) : BoundedIn U G := by
  obtain ⟨D, hD, hm⟩ := h
  exact ⟨D, hD, fun S hS => hm S (hGF hS)⟩

theorem realizeU (hD : D ⊆ U) (h : D.card < wdU U F) : ∃ S ∈ F, D ⊆ S := by
  by_contra hc
  push Not at hc
  exact absurd (wdU_le hD hc) (not_le.mpr h)

theorem wdU_mono (h : BoundedIn U F) (hGF : G ⊆ F) : wdU U G ≤ wdU U F := by
  obtain ⟨D, hD, he, hm⟩ := h.witness
  exact (wdU_le hD fun S hS => hm S (hGF hS)).trans he.le

theorem wdU_keep (h : BoundedIn U F) (hD : D ⊆ U) :
    wdU U F ≤ wdU U (keep F D) + D.card := by
  obtain ⟨E, hE, he, hm⟩ := (h.mono (filter_subset _ _ : keep F D ⊆ F)).witness
  have hmiss : Miss F (E ∪ D) := by
    intro S hS hsub
    exact hm S (mem_keep.mpr ⟨hS, subset_union_right.trans hsub⟩) (subset_union_left.trans hsub)
  calc wdU U F ≤ (E ∪ D).card := wdU_le (union_subset hE hD) hmiss
    _ ≤ E.card + D.card := card_union_le _ _
    _ = _ := by rw [he]; rfl

theorem wdU_empty : wdU U (∅ : Finset (Finset W)) = 0 :=
  Nat.eq_zero_of_le_zero (wdU_le (empty_subset U) (fun S hS => by simp at hS))

theorem nonempty_of_wdU_pos (h : 0 < wdU U F) : F.Nonempty := by
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty.mp hc, wdU_empty] at h
  exact lt_irrefl _ h

theorem wdU_pos_of_nonempty (hB : BoundedIn U F) (h : F.Nonempty) : 0 < wdU U F := by
  obtain ⟨D, _, he, hm⟩ := hB.witness
  obtain ⟨S, hS⟩ := h
  by_contra hc
  push Not at hc
  have : D.card = 0 := by omega
  rw [Finset.card_eq_zero] at this
  subst this
  exact hm S hS (empty_subset S)

/-- Families of small options are bounded in a large universe. -/
theorem boundedIn_of_card {b : ℕ} (hb : b < U.card) (h : ∀ S ∈ F, S.card ≤ b) :
    BoundedIn U F := by
  obtain ⟨D, hD, hc⟩ := Finset.exists_subset_card_eq (s := U) (n := b + 1) hb
  refine ⟨D, hD, fun S hS hsub => ?_⟩
  have := Finset.card_le_card hsub
  have := h S hS
  omega

/-- The norm of a family whose options lie in `U` is positive when nonempty,
and the family of all small subsets of `U` has norm `b+1`. -/
theorem wdU_all {b : ℕ} (hb : b < U.card) :
    wdU U (U.powerset.filter fun S => S.card ≤ b) = b + 1 := by
  apply le_antisymm
  · obtain ⟨D, hD, hc⟩ := Finset.exists_subset_card_eq (s := U) (n := b + 1) hb
    refine (wdU_le hD fun S hS hsub => ?_).trans hc.le
    have := Finset.card_le_card hsub
    have := (mem_filter.mp hS).2
    omega
  · have hB : BoundedIn U (U.powerset.filter fun S => S.card ≤ b) :=
      boundedIn_of_card hb (fun S hS => (mem_filter.mp hS).2)
    obtain ⟨D, hD, he, hm⟩ := hB.witness
    rw [← he]
    by_contra hc
    push Not at hc
    exact hm D (mem_filter.mpr ⟨mem_powerset.mpr hD, by omega⟩) subset_rfl

/-! ## The level-`k` norm -/

/-- Words of level `k`. -/
def words (k : ℕ) : Finset ℕ := range (2 ^ Nk k)

/-- The norm at level `k`. -/
def wd (k : ℕ) (F : Finset (Finset ℕ)) : ℕ := wdU (words k) F

/-- All options of level `k`: sets of at most `2^{B_k}` words. -/
def allOpts (k : ℕ) : Finset (Finset ℕ) :=
  (words k).powerset.filter fun S => S.card ≤ 2 ^ Bk k

theorem Bk_lt_Nk (k : ℕ) : Bk k < Nk k := by
  unfold Bk Nk
  apply Nat.pow_lt_pow_right (by norm_num)
  have := ex_ge k
  omega

theorem two_Bk_lt_words (k : ℕ) : 2 ^ Bk k < (words k).card := by
  unfold words
  rw [card_range]
  exact Nat.pow_lt_pow_right (by norm_num) (Bk_lt_Nk k)

/-- The family of all options has norm `2^{B_k}+1` (so condition (5) is satisfiable). -/
theorem wd_allOpts (k : ℕ) : wd k (allOpts k) = 2 ^ Bk k + 1 :=
  wdU_all (two_Bk_lt_words k)

theorem boundedIn_opts {k : ℕ} {F : Finset (Finset ℕ)} (h : ∀ S ∈ F, S.card ≤ 2 ^ Bk k) :
    BoundedIn (words k) F :=
  boundedIn_of_card (two_Bk_lt_words k) h

/-- Number of options: at most `(n+1)^b` subsets of size `≤ b` of `range n`. -/
theorem card_small_subsets (n b : ℕ) :
    ((range n).powerset.filter fun S => S.card ≤ b).card ≤ (n + 1) ^ b := by
  have hsurj : Set.SurjOn (fun f : Fin b → Fin (n + 1) =>
      ((univ.image fun i => (f i : ℕ)).erase n))
      (↑(univ : Finset (Fin b → Fin (n + 1))))
      (↑((range n).powerset.filter fun S => S.card ≤ b)) := by
    intro S hS
    simp only [coe_filter, Set.mem_setOf_eq, mem_powerset] at hS
    obtain ⟨hSn, hSb⟩ := hS
    -- enumerate `S` and pad with `n`
    let e := S.equivFin
    let f : Fin b → Fin (n + 1) := fun i =>
      if h : (i : ℕ) < S.card then ⟨(e.symm ⟨i, h⟩ : ℕ), by
        have := mem_range.mp (hSn (e.symm ⟨i, h⟩).2); omega⟩ else ⟨n, by omega⟩
    refine ⟨f, by simp, ?_⟩
    ext w
    simp only [mem_erase, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hwn, i, hi⟩
      by_cases h : (i : ℕ) < S.card
      · simp only [f, dif_pos h] at hi
        rw [← hi]
        exact (e.symm ⟨i, h⟩).2
      · simp only [f, dif_neg h] at hi
        exact absurd hi.symm hwn
    · intro hw
      refine ⟨fun h => ?_, ⟨(e ⟨w, hw⟩ : ℕ), by have := (e ⟨w, hw⟩).2; omega⟩, ?_⟩
      · subst h; exact absurd (hSn hw) (by simp)
      · have h : ((⟨(e ⟨w, hw⟩ : ℕ), by have := (e ⟨w, hw⟩).2; omega⟩ : Fin b) : ℕ) < S.card :=
          (e ⟨w, hw⟩).2
        simp only [f, dif_pos h]
        simp
  have := Finset.card_le_card_of_surjOn _ hsurj
  simpa using this

theorem card_allOpts (k : ℕ) : (allOpts k).card ≤ (2 ^ Nk k + 1) ^ 2 ^ Bk k :=
  card_small_subsets _ _

end

end E1154
