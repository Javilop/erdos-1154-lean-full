import Mathlib
import E1154.CTM.TailDensity
import E1154.CTM.AssemblyQ

/-!
# The density argument with rational witnesses (WP3b)

WP1's `TailForm` asks for the set of conditions forcing the generic tail path through a good
thinning to be definable over `N`, with `GoodThin Y C c` for an ambient real `C` and an ambient
real bucket ratio. `TailFormQ` is the same structure with `C : ℚ` and `GoodThinQ` (rational
bucket ratio) in the definable set: that set is definable over `N` when `Y` and `c` are in
`N`. `TailFormQ.tailGenericQ` is WP1's density argument (`TailForm.tailGeneric`) for it.

Search record (26 Dec 2026): WP1's `TailDensity` (`FrozenData`, `TailForm`, `goodSet_dense`,
`tailGeneric`) is copied with `GoodThinQ`; nothing else is new.
-/

universe u

namespace E1154.CTM

open TopologyByExample.Forcing Erdos1154 E1154

/-- **What the forcing side provides for Proposition `tail`**, rational form. -/
structure TailFormQ (N : Set ZFSet.{u}) [TransitiveModel N] (K : Coding) (x : ℝ)
    (Y : Set (ℝ × ℝ)) (C : ℚ) (c : LineCode) where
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
  /-- the conditions forcing the generic tail path through a good thinning (rational form) form
  a definable class over `N` -/
  definable : Definable1 N (fun q' => ∃ q ∈ Q.P, TF q ∧ Q.Le q' q ∧
    ∃ T' : Tables (sys q).I, K.tables (sys q).ι T' ∧ GoodThinQ Y C c (sys q).T (sys q).R T' ∧
      Forces q' q T')

namespace TailFormQ

variable {N : Set ZFSet.{u}} [TransitiveModel N] {K : Coding} {x : ℝ} {Y : Set (ℝ × ℝ)}
  {C : ℚ} {c : LineCode}

/-- The conditions forcing the generic tail path through a good thinning. -/
def GoodP (F : TailFormQ N K x Y C c) (q' : ZFSet.{u}) : Prop :=
  ∃ q ∈ F.Q.P, F.TF q ∧ F.Q.Le q' q ∧
    ∃ T' : Tables (F.sys q).I, K.tables (F.sys q).ι T' ∧
      GoodThinQ Y C c (F.sys q).T (F.sys q).R T' ∧ F.Forces q' q T'

/-- The set of those conditions, a member of `N`. -/
noncomputable def goodSet (F : TailFormQ N K x Y C c) : ZFSet.{u} := ZFSet.sep F.GoodP F.Q.P

theorem goodSet_mem (F : TailFormQ N K x Y C c) : F.goodSet ∈ N :=
  TransitiveModel.sep_mem_of_definable F.definable F.Q.P_mem

/-- Under the hypothesis of `TailGenericQ`, the good conditions are dense. -/
theorem goodSet_dense (F : TailFormQ N K x Y C c)
    (hyp : ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Countable I] (ι : I ↪ ℕ) (i₀ : I)
      (T : Tables I) (A : Activation T) (R : Reading I), FrozenSystem K ι i₀ T A R →
      ∃ T' : Tables I, K.tables ι T' ∧ GoodThinQ Y C c T R T') :
    F.Q.IsDense F.goodSet := by
  intro p hp
  obtain ⟨q, hq, hqp, htf⟩ := F.tf_dense p hp
  obtain ⟨T', hT', hgood⟩ := hyp (F.sys q).I (F.sys q).ι (F.sys q).i₀ (F.sys q).T (F.sys q).A
    (F.sys q).R (F.tf_frozen q hq htf)
  obtain ⟨q', hq', hq'q, hforces⟩ := F.thin q hq htf T' hT' hgood.1 hgood.2.1
  refine ⟨q', ZFSet.mem_sep.mpr ⟨hq', q, hq, htf, hq'q, T', hT', hgood, hforces⟩, ?_⟩
  exact F.Q.le_trans hq'q hqp

/-- **The density argument**, rational form: a `TailFormQ` gives `TailGenericQ`. -/
theorem tailGenericQ (F : TailFormQ N K x Y C c) : TailGenericQ K x Y C c := by
  intro hyp
  obtain ⟨q', hq'H, hq'D⟩ := F.generic.meets_dense _ F.goodSet_mem (F.goodSet_dense hyp)
  obtain ⟨-, q, hq, htf, -, T', -, hgood, hforces⟩ := ZFSet.mem_sep.mp hq'D
  obtain ⟨g, hg, hval⟩ := F.generic_path q q' T' hq'H hforces
  exact ⟨(F.sys q).I, inferInstance, inferInstance, inferInstance, (F.sys q).ι, (F.sys q).i₀,
    (F.sys q).T, (F.sys q).A, (F.sys q).R, F.tf_frozen q hq htf, T', hgood.goodThin, g, hg, hval⟩

end TailFormQ

end E1154.CTM
