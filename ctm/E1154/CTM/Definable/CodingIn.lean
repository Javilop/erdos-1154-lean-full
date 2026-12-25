import Mathlib
import E1154.CTM.AssemblyStubs
import E1154.CTM.RowCode
import E1154.CTM.Reals

/-!
# The coding of a transitive model (WP3, interface agreed with WP5)

`codingIn N : Coding` is the coding of the elements of a transitive model `N` (the `Coding` of
`AssemblyStubs`):
- reals, line codes, plane codes and sets of pairs: WP1's `RealsIn`, `LineCodeIn`,
  `PlaneCodeIn`, `Set2In`;
- an index `ι : I ↪ ℕ` is coded in `N` when the pulled-back order and the range of `ι` are reals
  of `N`;
- tables and readings: their row codes (`rowCode`, `digitCode`, `RowCode.lean`) are reals of `N`.

WP5's `tableLemmaIn` is stated for `codingIn N`. The projections are definitional
(`codingIn_pairs` etc.).

Search record: glue between `AssemblyStubs` (WP3), `RowCode` (WP5) and `Reals` (WP1); no
generic content.
-/

universe u

namespace E1154.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller E1154

/-- The coding of the elements of `N`. -/
def codingIn (N : Set ZFSet.{u}) : Coding where
  reals := RealsIn N
  lineCode := LineCodeIn N
  planeCode := PlaneCodeIn N
  pairs := Set2In N
  index := fun {I} _ ι =>
    FilterMiller.Real N {n | ∃ i i' : I, n = Nat.pair (ι i) (ι i') ∧ i < i'} ∧
      FilterMiller.Real N {m | ∃ i, ι i = m}
  tables := fun {_} _ ι T => FilterMiller.Real N (rowCode ι T)
  reading := fun {_} ι R => FilterMiller.Real N (digitCode ι R)

variable (N : Set ZFSet.{u})

@[simp] theorem codingIn_reals : (codingIn N).reals = RealsIn N := rfl

@[simp] theorem codingIn_lineCode (c : LineCode) : (codingIn N).lineCode c ↔ LineCodeIn N c :=
  Iff.rfl

@[simp] theorem codingIn_planeCode (e : PlaneCode) :
    (codingIn N).planeCode e ↔ PlaneCodeIn N e := Iff.rfl

@[simp] theorem codingIn_pairs (Y : Set (ℝ × ℝ)) : (codingIn N).pairs Y ↔ Set2In N Y := Iff.rfl

@[simp] theorem codingIn_index {I : Type} [LinearOrder I] (ι : I ↪ ℕ) :
    (codingIn N).index ι ↔
      FilterMiller.Real N {n | ∃ i i' : I, n = Nat.pair (ι i) (ι i') ∧ i < i'} ∧
        FilterMiller.Real N {m | ∃ i, ι i = m} :=
  Iff.rfl

@[simp] theorem codingIn_tables {I : Type} [LinearOrder I] (ι : I ↪ ℕ) (T : Tables I) :
    (codingIn N).tables ι T ↔ FilterMiller.Real N (rowCode ι T) := Iff.rfl

@[simp] theorem codingIn_reading {I : Type} (ι : I ↪ ℕ) (R : Reading I) :
    (codingIn N).reading ι R ↔ FilterMiller.Real N (digitCode ι R) := Iff.rfl

end E1154.CTM
