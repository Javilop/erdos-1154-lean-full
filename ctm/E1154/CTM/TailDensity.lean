import Mathlib
import TopologyByExample.Forcing.Layer008
import TopologyByExample.Forcing.FilterMiller.Calculus
import E1154.CTM.TailFreeze

/-!
# The density argument of Proposition `tail` (WP1, for WP2's `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §6, proof of Proposition `tail`): apply
Theorem 6 in the extension by the prefix of length `θ` to the frozen tail tables, choose the
resulting thinning by the maximum principle, lift it by Lemma `thin`, and conclude that the
generic tail path passes through a good thinning.

`TailForm N K x Y C c` collects what the forcing side provides over the stage model `N = N_θ`
(coded by `K`), for the real `x` of the final model:
* a forcing `Q` of `N` with an `N`-generic filter `H` (the tail of the iteration over `N_θ`);
* table-form conditions (`TF`), dense in `Q`, each with a frozen tail system `sys q`
  (`FrozenSystem K`; from the ground table form of WP2's fusion by `TailFreeze`);
* Lemma `thin`: a thinning of the frozen tables of `q`, coded in `N`, with loss `o(B_k)`, is
  forced through by some `q' ≤ q` (`Forces q' q T'`);
* the generic path: if `q' ∈ H` forces the generic tail path through `T'`, some legal path of
  `T'` reads `x`;
* definability over `N` of the set of conditions that force the generic tail path through a
  good thinning (with WP5's definable form of `GoodThin`, Lemma C).

`tailGeneric_of_tailForm` derives `TailGeneric K x Y C c`. The set of conditions forcing
through a good thinning is dense, by the hypothesis of `TailGeneric` (every frozen system has a
good thinning coded in `N`) and Lemma `thin`. It belongs to `N`, so `H` meets it.

**Search record (25 Dec 2026).** topology-by-example@`bc1c08a`: `ForcingPoset`, `IsDense`,
`IsGeneric` (`Layer006`, `Layer008`), `TransitiveModel.sep_mem_of_definable`. Core
`AssemblyStubs` (`TailGeneric`, `FrozenSystem`, `GoodThin`). No density argument for table
systems exists to reuse.
-/

universe u

namespace E1154.CTM

open TopologyByExample.Forcing Erdos1154 E1154

/-- A frozen tail system: index type, embedding in `ℕ`, least coordinate, tables, activation,
reading. -/
structure FrozenData where
  I : Type
  [lo : LinearOrder I]
  [wf : WellFoundedLT I]
  [ct : Countable I]
  ι : I ↪ ℕ
  i₀ : I
  T : Tables I
  A : Activation T
  R : Reading I

attribute [instance] FrozenData.lo FrozenData.wf FrozenData.ct

/-- **What the forcing side provides for Proposition `tail`** over the stage model `N`. -/
structure TailForm (N : Set ZFSet.{u}) [TransitiveModel N] (K : Coding) (x : ℝ)
    (Y : Set (ℝ × ℝ)) (C : ℝ) (c : LineCode) where
  /-- the tail forcing over `N` -/
  Q : ForcingPoset N
  /-- its generic filter -/
  H : Set ZFSet.{u}
  generic : IsGeneric Q H
  /-- table-form conditions -/
  TF : ZFSet.{u} → Prop
  /-- the frozen tail system of a table-form condition -/
  sys : ZFSet.{u} → FrozenData
  /-- `Forces q' q T'`: `q'` forces the generic tail path of `q` through `T'` -/
  Forces : ZFSet.{u} → (q : ZFSet.{u}) → Tables (sys q).I → Prop
  tf_dense : ∀ p ∈ Q.P, ∃ q ∈ Q.P, Q.Le q p ∧ TF q
  tf_frozen : ∀ q ∈ Q.P, TF q →
    FrozenSystem K (sys q).ι (sys q).i₀ (sys q).T (sys q).A (sys q).R
  /-- Lemma `thin` -/
  thin : ∀ q ∈ Q.P, TF q → ∀ T' : Tables (sys q).I, K.tables (sys q).ι T' →
    Thinning (sys q).T T' → (∃ ε, LittleO ε ∧ LossBound (sys q).T T' ε) →
    ∃ q' ∈ Q.P, Q.Le q' q ∧ Forces q' q T'
  /-- the generic tail path reads `x` -/
  generic_path : ∀ q q' (T' : Tables (sys q).I), q' ∈ H → Forces q' q T' →
    ∃ g : Path (sys q).I, T'.Legal g ∧ (sys q).R.val g = x
  /-- the conditions forcing the generic tail path through a good thinning form a definable
  class over `N` -/
  definable : Definable1 N (fun q' => ∃ q ∈ Q.P, TF q ∧ Q.Le q' q ∧
    ∃ T' : Tables (sys q).I, K.tables (sys q).ι T' ∧ GoodThin Y C c (sys q).T (sys q).R T' ∧
      Forces q' q T')

namespace TailForm

variable {N : Set ZFSet.{u}} [TransitiveModel N] {K : Coding} {x : ℝ} {Y : Set (ℝ × ℝ)}
  {C : ℝ} {c : LineCode}

/-- The conditions forcing the generic tail path through a good thinning. -/
def GoodP (F : TailForm N K x Y C c) (q' : ZFSet.{u}) : Prop :=
  ∃ q ∈ F.Q.P, F.TF q ∧ F.Q.Le q' q ∧
    ∃ T' : Tables (F.sys q).I, K.tables (F.sys q).ι T' ∧
      GoodThin Y C c (F.sys q).T (F.sys q).R T' ∧ F.Forces q' q T'

/-- The set of those conditions, a member of `N`. -/
noncomputable def goodSet (F : TailForm N K x Y C c) : ZFSet.{u} := ZFSet.sep F.GoodP F.Q.P

theorem goodSet_mem (F : TailForm N K x Y C c) : F.goodSet ∈ N :=
  TransitiveModel.sep_mem_of_definable F.definable F.Q.P_mem

/-- Under the hypothesis of `TailGeneric`, the good conditions are dense. -/
theorem goodSet_dense (F : TailForm N K x Y C c)
    (hyp : ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Countable I] (ι : I ↪ ℕ) (i₀ : I)
      (T : Tables I) (A : Activation T) (R : Reading I), FrozenSystem K ι i₀ T A R →
      ∃ T' : Tables I, K.tables ι T' ∧ GoodThin Y C c T R T') :
    F.Q.IsDense F.goodSet := by
  intro p hp
  obtain ⟨q, hq, hqp, htf⟩ := F.tf_dense p hp
  obtain ⟨T', hT', hgood⟩ := hyp (F.sys q).I (F.sys q).ι (F.sys q).i₀ (F.sys q).T (F.sys q).A
    (F.sys q).R (F.tf_frozen q hq htf)
  obtain ⟨q', hq', hq'q, hforces⟩ := F.thin q hq htf T' hT' hgood.1 hgood.2.1
  refine ⟨q', ZFSet.mem_sep.mpr ⟨hq', q, hq, htf, hq'q, T', hT', hgood, hforces⟩, ?_⟩
  exact F.Q.le_trans hq'q hqp

/-- **The density argument**: a `TailForm` gives the forcing input `TailGeneric`. -/
theorem tailGeneric (F : TailForm N K x Y C c) : TailGeneric K x Y C c := by
  intro hyp
  obtain ⟨q', hq'H, hq'D⟩ := F.generic.meets_dense _ F.goodSet_mem (F.goodSet_dense hyp)
  obtain ⟨-, q, hq, htf, -, T', -, hgood, hforces⟩ := ZFSet.mem_sep.mp hq'D
  obtain ⟨g, hg, hval⟩ := F.generic_path q q' T' hq'H hforces
  exact ⟨(F.sys q).I, inferInstance, inferInstance, inferInstance, (F.sys q).ι, (F.sys q).i₀,
    (F.sys q).T, (F.sys q).A, (F.sys q).R, F.tf_frozen q hq htf, T', hgood, g, hg, hval⟩

end TailForm

end E1154.CTM
