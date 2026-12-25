import Mathlib
import E1154.Game

/-!
# Canonical dependency lists and canonical finite closures

The dependency list of a move is the set of essential coordinates of its table
(`mem_deps_iff`): it is determined by the table at that move, with no choice. The closure of a finite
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

section Essential

variable {I : Type}

/-! ## Essential coordinates

A coordinate is essential for a function of paths when changing the path at that coordinate
alone can change the value. A function that depends only on a finite set `S` of coordinates
depends only on its essential ones, and these all lie in `S`. So the essential coordinates
are a canonical finite base, determined by the function alone (no choice of base). -/

/-- Coordinate `ν` is essential for `f`. -/
def Essential {Y : Type*} (f : Path I → Y) (ν : Move I) : Prop :=
  ∃ x y : Path I, (∀ ρ, ρ ≠ ν → x ρ = y ρ) ∧ f x ≠ f y

/-- The essential coordinates of `f` inside `S`. -/
def essOf {Y : Type*} (f : Path I → Y) (S : Finset (Move I)) : Finset (Move I) :=
  S.filter (Essential f)

theorem essential_mem {Y : Type*} {f : Path I → Y} {S : Finset (Move I)}
    (hS : ∀ x y : Path I, (∀ ν ∈ S, x ν = y ν) → f x = f y) {ν : Move I}
    (h : Essential f ν) : ν ∈ S := by
  by_contra hν
  obtain ⟨x, y, hxy, hne⟩ := h
  exact hne (hS x y fun ρ hρ => hxy ρ fun e => hν (e ▸ hρ))

/-- Changing a path only at inessential coordinates does not change the value. -/
theorem eq_of_inessential {Y : Type*} (f : Path I → Y) :
    ∀ E : Finset (Move I), (∀ ν ∈ E, ¬ Essential f ν) →
      ∀ x z : Path I, (∀ ρ, ρ ∉ E → x ρ = z ρ) → f x = f z := by
  intro E
  refine Finset.induction_on E ?_ ?_
  · intro _ x z h
    exact congrArg f (funext fun ρ => h ρ (by simp))
  · intro a E ha ih hE x z h
    have hna : ¬ Essential f a := hE a (mem_insert_self a E)
    have h1 : f x = f (Function.update x a (z a)) := by
      by_contra hne
      exact hna ⟨x, Function.update x a (z a),
        fun ρ hρ => (Function.update_of_ne hρ _ _).symm, hne⟩
    rw [h1]
    refine ih (fun ν hν => hE ν (mem_insert_of_mem hν)) _ _ fun ρ hρ => ?_
    by_cases hρa : ρ = a
    · subst hρa
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hρa]
      exact h ρ (by simp [hρa, hρ])

theorem mem_essOf {Y : Type*} {f : Path I → Y} {S : Finset (Move I)}
    (hS : ∀ x y : Path I, (∀ ν ∈ S, x ν = y ν) → f x = f y) {ν : Move I} :
    ν ∈ essOf f S ↔ Essential f ν :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨essential_mem hS h, h⟩⟩

/-- A function with a finite base depends only on its essential coordinates. -/
theorem essOf_eq {Y : Type*} {f : Path I → Y} {S : Finset (Move I)}
    (hS : ∀ x y : Path I, (∀ ν ∈ S, x ν = y ν) → f x = f y) (x y : Path I)
    (h : ∀ ν ∈ essOf f S, x ν = y ν) : f x = f y := by
  set E := S.filter (fun ν => ¬ Essential f ν)
  let w : Path I := fun ρ => if ρ ∈ E then y ρ else x ρ
  have h1 : f x = f w :=
    eq_of_inessential f E (fun ν hν => (mem_filter.mp hν).2) x w
      (fun ρ hρ => by simp only [w, if_neg hρ])
  rw [h1]
  refine hS w y fun ρ hρ => ?_
  by_cases he : Essential f ρ
  · have hρE : ρ ∉ E := fun h' => (mem_filter.mp h').2 he
    simp only [w, if_neg hρE]
    exact h ρ (mem_filter.mpr ⟨hρ, he⟩)
  · have hρE : ρ ∈ E := mem_filter.mpr ⟨hρ, he⟩
    simp only [w, if_pos hρE]

end Essential

variable {I : Type} [LinearOrder I] [WellFoundedLT I]

/-! ## Canonical dependency lists -/

/-- Canonical dependency list: the essential coordinates of the table at `μ`. -/
def deps (T : Tables I) (μ : Move I) : Finset (Move I) :=
  essOf (T.offer μ) (Classical.choose (T.based μ))

/-- **The dependency list is canonical**: its members are the essential coordinates. -/
theorem mem_deps_iff {T : Tables I} {μ ν : Move I} : ν ∈ deps T μ ↔ Essential (T.offer μ) ν :=
  mem_essOf (Classical.choose_spec (T.based μ)).2

theorem deps_lt (T : Tables I) (μ : Move I) : ∀ ν ∈ deps T μ, mlt ν μ :=
  fun ν hν => (Classical.choose_spec (T.based μ)).1 ν (mem_filter.mp hν).1

theorem deps_eq (T : Tables I) (μ : Move I) (x y : Path I)
    (h : ∀ ν ∈ deps T μ, x ν = y ν) : T.offer μ x = T.offer μ y :=
  essOf_eq (Classical.choose_spec (T.based μ)).2 x y h

theorem choose_based_congr {μ : Move I} {f g : Path I → Finset Opt}
    (hf : Based mlt μ f) (hg : Based mlt μ g) (h : f = g) :
    Classical.choose hf = Classical.choose hg := by
  subst h; rfl

theorem deps_congr {T T' : Tables I} {μ : Move I} (h : T.offer μ = T'.offer μ) :
    deps T μ = deps T' μ := by
  ext ν
  rw [mem_deps_iff, mem_deps_iff, h]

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
