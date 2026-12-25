import Mathlib
import E1154.Game

/-!
# Canonical dependency lists and canonical finite closures

The dependency list of a move is the one chosen from `Tables.based`; by proof
irrelevance it depends only on the table at that move. The closure of a finite
set of moves is the least set closed under these lists; it is finite
(`Arena.finite_closure`) and depends only on the tables at its own moves.
-/

open Finset

namespace E1154

open Erdos1154 Erdos1154.Arena

noncomputable section

open Classical in
attribute [local instance] Classical.propDecidable

set_option linter.unusedSectionVars false

variable {I : Type} [LinearOrder I] [WellFoundedLT I]

/-- Canonical dependency list. -/
def deps (T : Tables I) (μ : Move I) : Finset (Move I) := Classical.choose (T.based μ)

theorem deps_lt (T : Tables I) (μ : Move I) : ∀ ν ∈ deps T μ, mlt ν μ :=
  (Classical.choose_spec (T.based μ)).1

theorem deps_eq (T : Tables I) (μ : Move I) (x y : Path I)
    (h : ∀ ν ∈ deps T μ, x ν = y ν) : T.offer μ x = T.offer μ y :=
  (Classical.choose_spec (T.based μ)).2 x y h

theorem choose_based_congr {μ : Move I} {f g : Path I → Finset Opt}
    (hf : Based mlt μ f) (hg : Based mlt μ g) (h : f = g) :
    Classical.choose hf = Classical.choose hg := by
  subst h; rfl

theorem deps_congr {T T' : Tables I} {μ : Move I} (h : T.offer μ = T'.offer μ) :
    deps T μ = deps T' μ :=
  choose_based_congr (T.based μ) (T'.based μ) h

/-- One closure step. -/
def clStep (T : Tables I) (s : Finset (Move I)) : Finset (Move I) := s ∪ s.biUnion (deps T)

/-- Iterated closure steps. -/
def clIter (T : Tables I) (s : Finset (Move I)) : ℕ → Finset (Move I)
  | 0 => s
  | n + 1 => clStep T (clIter T s n)

theorem clIter_sub_of_closed (T : Tables I) (s V : Finset (Move I)) (hs : s ⊆ V)
    (hV : ∀ μ ∈ V, deps T μ ⊆ V) : ∀ n, clIter T s n ⊆ V := by
  intro n
  induction n with
  | zero => exact hs
  | succ n ih =>
    intro μ hμ
    rcases mem_union.mp hμ with h | h
    · exact ih h
    · obtain ⟨ν, hν, hμν⟩ := mem_biUnion.mp h
      exact hV ν (ih hν) hμν

theorem clIter_mono (T : Tables I) (s : Finset (Move I)) : Monotone (clIter T s) := by
  apply monotone_nat_of_le_succ
  intro n
  exact subset_union_left

theorem exists_closed (T : Tables I) (s : Finset (Move I)) :
    ∃ V : Finset (Move I), s ⊆ V ∧ ∀ μ ∈ V, deps T μ ⊆ V := by
  obtain ⟨V, hV, hc⟩ := finite_closure (mlt_wf (I := I)) (deps T) (deps_lt T) s
  exact ⟨V, hV, fun μ hμ ν hν => hc μ hμ hν⟩

theorem clSet_finite (T : Tables I) (s : Finset (Move I)) :
    (⋃ n, (↑(clIter T s n) : Set (Move I))).Finite := by
  obtain ⟨V, hV, hc⟩ := exists_closed T s
  exact V.finite_toSet.subset (Set.iUnion_subset fun n => coe_subset.mpr
    (clIter_sub_of_closed T s V hV hc n))

/-- The canonical closure. -/
def cl (T : Tables I) (s : Finset (Move I)) : Finset (Move I) := (clSet_finite T s).toFinset

theorem mem_cl {T : Tables I} {s : Finset (Move I)} {μ : Move I} :
    μ ∈ cl T s ↔ ∃ n, μ ∈ clIter T s n := by
  unfold cl
  simp

theorem subset_cl (T : Tables I) (s : Finset (Move I)) : s ⊆ cl T s :=
  fun μ hμ => mem_cl.mpr ⟨0, hμ⟩

theorem deps_sub_cl (T : Tables I) (s : Finset (Move I)) {μ : Move I} (hμ : μ ∈ cl T s) :
    deps T μ ⊆ cl T s := by
  obtain ⟨n, hn⟩ := mem_cl.mp hμ
  intro ν hν
  exact mem_cl.mpr ⟨n + 1, mem_union_right _ (mem_biUnion.mpr ⟨μ, hn, hν⟩)⟩

theorem clIter_sub_cl (T : Tables I) (s : Finset (Move I)) (n : ℕ) : clIter T s n ⊆ cl T s :=
  fun _ h => mem_cl.mpr ⟨n, h⟩

/-- The closure is closed in the sense of the game. -/
theorem cl_closed (T : Tables I) (s : Finset (Move I)) : Closed T.offer (cl T s) := by
  intro ν hν x x' h
  exact deps_eq T ν x x' fun ρ hρ => h ρ (deps_sub_cl T s hν hρ) (deps_lt T ν ρ hρ)

/-- The closure depends only on the tables at its own moves. -/
theorem cl_congr {T T' : Tables I} (s : Finset (Move I))
    (h : ∀ μ ∈ cl T s, T.offer μ = T'.offer μ) : cl T' s = cl T s := by
  have hit : ∀ n, clIter T' s n = clIter T s n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [clIter, clStep, ih]
      congr 1
      apply biUnion_congr rfl
      intro μ hμ
      exact (deps_congr (h μ (clIter_sub_cl T s n hμ))).symm
  ext μ
  simp only [mem_cl, hit]

end

end E1154
