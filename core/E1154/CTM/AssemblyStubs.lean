import Mathlib
import E1154.Tables

/-!
# Interfaces of the forcing assembly (WP3) with WP1, WP2 and WP5

This file contains **statements only**: `Prop`-valued definitions. Nothing here is an axiom
and nothing uses `sorry`. WP3's reductions (`AssemblyTail`, `AssemblyUnion`, `Final*`) take
these statements as hypotheses. Each one is discharged by the work package named in its
docstring:

* `Coding`: how the objects of a transitive model `N` are seen in the ambient universe
  (WP1 for reals, codes and sets of pairs; WP5 for index orders, tables and readings);
* `TableLemmaIn K`: Theorem 6 inside `N` (WP5, `tableLemmaIn`; see `DEFINABILITY-DESIGN.md`);
* `TailGeneric`: the forcing input of Proposition `tail` (WP2: fusion into table form with `θ`
  activated first, freezing, Lemma `thin`, the maximum principle and genericity).

The coding predicates are abstract here so that WP3 compiles before WP1, WP2 and WP5 land.
When they land, `Coding` is instantiated, for each stage `N_θ`, by their concrete predicates.

## Search record

These are new statements about this paper. The only things reused are core
`E1154.Tables` (`Tables`, `Reading`, `Rate`, `AvoidWords`, `Thinning`, `LossBound`,
`LittleO`, `HitTest`, `box`) and core `E1154.Codes` (`LineCode`, `PlaneCode`,
`HasExponent`, `limsupSet`).
-/

open Set

namespace E1154.CTM

open Erdos1154 E1154

/-- The objects of a transitive model `N`, seen as ambient objects through coding predicates.
`index ι` says that the range of `ι : I ↪ ℕ`, and the order of `I` pulled back along `ι`,
are reals of `N`. `tables ι T` and `reading ι R` say that the row codes of `T` and `R`, read
through `ι`, are reals of `N` (`DEFINABILITY-DESIGN.md` §2). -/
structure Coding where
  /-- the reals of `N` -/
  reals : Set ℝ
  /-- line codes that are elements of `N` -/
  lineCode : LineCode → Prop
  /-- plane codes that are elements of `N` -/
  planeCode : PlaneCode → Prop
  /-- `Y` is the set of decoded pairs of some element of `N` -/
  pairs : Set (ℝ × ℝ) → Prop
  /-- index orders coded in `N` -/
  index : ∀ {I : Type} [LinearOrder I], (I ↪ ℕ) → Prop
  /-- table systems coded in `N` -/
  tables : ∀ {I : Type} [LinearOrder I], (I ↪ ℕ) → Tables I → Prop
  /-- readings coded in `N` -/
  reading : ∀ {I : Type}, (I ↪ ℕ) → Reading I → Prop

/-- `dim Y > s` computed inside the model, through its plane codes of rational exponent
(Lemma `code` applied in the model). -/
def Coding.DimGt (K : Coding) (Y : Set (ℝ × ℝ)) (s : ℚ) : Prop :=
  ∃ d : ℚ, s < d ∧ ∀ e : PlaneCode, K.planeCode e → HasExponent e d → ¬ Y ⊆ limsupSet cell2 e

/-- The conclusion of Theorem 6 for one table system: a thinning with loss `o(B_k)`, and a
parameter of `Y` that every legal path of the thinning eventually misses. The path
quantifier ranges over **all ambient** paths. -/
def GoodThin {I : Type} [LinearOrder I] (Y : Set (ℝ × ℝ)) (C : ℝ) (c : LineCode)
    (T : Tables I) (R : Reading I) (T' : Tables I) : Prop :=
  Thinning T T' ∧ (∃ ε, LittleO ε ∧ LossBound T T' ε) ∧
    ∃ y ∈ Y, ∃ q > (1 : ℝ), ∃ j₁, ∀ x, T'.Legal x → ∀ j ≥ j₁, ¬ HitTest R q C c y x j

/-- **Theorem 6 inside the model `N`**, to be proved by WP5 as `tableLemmaIn`. The data are
coded in `N`. The dimension hypothesis uses the plane codes of `N`. The thinning is coded in
`N` through the same `ι`. The conclusion about paths is ambient. Compare
`E1154.TableLemma`, the ambient statement. -/
def TableLemmaIn (K : Coding) : Prop :=
  ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Countable I] (ι : I ↪ ℕ) (i₀ : I),
    (∀ i, i₀ ≤ i) → K.index ι →
  ∀ (T : Tables I) (A : Activation T) (R : Reading I), K.tables ι T → K.reading ι R →
    Rate T A → AvoidWords T R i₀ →
  ∀ (C t : ℚ), 0 < C → 0 < t → t < 1 →
  ∀ (c : LineCode), K.lineCode c → HasExponent c t →
  ∀ (Y : Set (ℝ × ℝ)), K.pairs Y → Y ⊆ box C → K.DimGt Y (2 * t) →
  ∃ T' : Tables I, K.tables ι T' ∧ GoodThin Y C c T R T'

/-- The frozen tail table systems at a stage, in the sense of Proposition `tail`:
- index, tables and reading coded in `N_θ`;
- least coordinate `i₀` (the coordinate `θ`);
- the rate (5) and the exclusion (6) on all legal paths. -/
def FrozenSystem (K : Coding) {I : Type} [LinearOrder I] (ι : I ↪ ℕ) (i₀ : I) (T : Tables I)
    (A : Activation T) (R : Reading I) : Prop :=
  (∀ i, i₀ ≤ i) ∧ K.index ι ∧ K.tables ι T ∧ K.reading ι R ∧ Rate T A ∧ AvoidWords T R i₀

/-- **The forcing input of Proposition `tail`**, to be proved by WP2:
- §5.3, fusion into table form with `θ` activated first;
- §6, freezing of the branches below `θ`;
- Lemma `thin`, the maximum principle, and genericity.

`K` codes the stage `N_θ`, and `x` is a real of the final model in `[0,1)` outside
`Z(S^θ)`. Suppose every frozen tail table system of `x` admits a good thinning coded in
`N_θ`. Then, for some frozen system, the generic tail path passes through a good thinning
and reads `x`.

`GoodThin Y C c` is arithmetical in the row codes (Lemma C,
`AssemblyRows.noHit_iff_rows`). That is what makes the dense set of the proof definable in
the ground model. -/
def TailGeneric (K : Coding) (x : ℝ) (Y : Set (ℝ × ℝ)) (C : ℝ) (c : LineCode) : Prop :=
  (∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Countable I] (ι : I ↪ ℕ) (i₀ : I)
      (T : Tables I) (A : Activation T) (R : Reading I), FrozenSystem K ι i₀ T A R →
      ∃ T' : Tables I, K.tables ι T' ∧ GoodThin Y C c T R T') →
  ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Countable I) (ι : I ↪ ℕ) (i₀ : I)
    (T : Tables I) (A : Activation T) (R : Reading I), FrozenSystem K ι i₀ T A R ∧
    ∃ T' : Tables I, GoodThin Y C c T R T' ∧ ∃ g : Path I, T'.Legal g ∧ R.val g = x

end E1154.CTM
