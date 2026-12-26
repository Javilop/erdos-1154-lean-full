import E1154.CTM.TailDensityQ

/-!
# The density argument with frozen data as parameters (WP3b)

`TailFormQ` (WP1's `TailForm` with rational witnesses) indexes the frozen systems by the
conditions of the tail forcing, and asks for the set of conditions forcing the generic tail
path through a good thinning to be definable over the stage model `N`. In the construction of
§5.3 and §6 the frozen system of a condition is computed from ground tables of the condition,
which live in the ground model `M`, not in `N`'s language. `TailFormR` indexes the frozen systems
by data `D ∈ N` of a fixed shape instead, with a relation `Valid q D` ("the data `D` are read
off `q`") that need not be definable, and only asks for density below a condition `q₀` of the
generic filter (the reading of the real is fixed by `q₀`).

`TailFormR.tailGenericQ` is WP1's density argument for it: the conditions forcing the generic
tail path of some data through a good thinning are dense below `q₀`, so the generic filter
meets them.

Search record (26 Dec 2026): `TailDensityQ` (`TailFormQ`, `goodSet_dense`, `tailGenericQ`);
topology-by-example `IsGeneric.meets_denseBelow`. New: `TailFormR` and its density argument.
-/

universe u

namespace E1154.CTM

open TopologyByExample.Forcing Erdos1154 E1154

/-- **What the forcing side provides for Proposition `tail`**, with frozen data as parameters. -/
structure TailFormR (N : Set ZFSet.{u}) [TransitiveModel N] (K : Coding) (x : ℝ)
    (Y : Set (ℝ × ℝ)) (C : ℚ) (c : LineCode) where
  /-- the tail forcing over `N` -/
  Q : ForcingPoset N
  /-- its generic filter -/
  H : Set ZFSet.{u}
  generic : IsGeneric Q H
  /-- the shape of the frozen data -/
  Shape : ZFSet.{u} → Prop
  /-- the frozen tail system of data -/
  sys : ZFSet.{u} → FrozenData
  frozen : ∀ D, Shape D →
    FrozenSystem K (sys D).ι (sys D).i₀ (sys D).T (sys D).A (sys D).R
  /-- `Forces q' D T'`: `q'` forces the generic tail path of the data `D` through `T'` -/
  Forces : ZFSet.{u} → (D : ZFSet.{u}) → Tables (sys D).I → Prop
  /-- the condition fixing the reading -/
  q₀ : ZFSet.{u}
  q₀_mem : q₀ ∈ H
  /-- `Valid q D`: the data `D` are read off the condition `q` -/
  Valid : ZFSet.{u} → ZFSet.{u} → Prop
  valid_dense : ∀ p ∈ Q.P, Q.Le p q₀ → ∃ q ∈ Q.P, Q.Le q p ∧ ∃ D, Shape D ∧ Valid q D
  /-- Lemma `thin` -/
  thin : ∀ q ∈ Q.P, ∀ D, Shape D → Valid q D → ∀ T' : Tables (sys D).I,
    K.tables (sys D).ι T' → Thinning (sys D).T T' →
    (∃ ε, LittleO ε ∧ LossBound (sys D).T T' ε) → ∃ q' ∈ Q.P, Q.Le q' q ∧ Forces q' D T'
  /-- the generic tail path reads `x` -/
  generic_path : ∀ q' D (T' : Tables (sys D).I), Shape D → q' ∈ H → Forces q' D T' →
    ∃ g : Path (sys D).I, T'.Legal g ∧ (sys D).R.val g = x
  /-- the conditions forcing the generic tail path of some data through a good thinning form a
  definable class over `N` -/
  definable : Definable1 N (fun q' => ∃ D, Shape D ∧ ∃ T' : Tables (sys D).I,
    K.tables (sys D).ι T' ∧ GoodThinQ Y C c (sys D).T (sys D).R T' ∧ Forces q' D T')

namespace TailFormR

variable {N : Set ZFSet.{u}} [TransitiveModel N] {K : Coding} {x : ℝ} {Y : Set (ℝ × ℝ)}
  {C : ℚ} {c : LineCode}

/-- The conditions forcing the generic tail path of some data through a good thinning. -/
def GoodP (F : TailFormR N K x Y C c) (q' : ZFSet.{u}) : Prop :=
  ∃ D, F.Shape D ∧ ∃ T' : Tables (F.sys D).I, K.tables (F.sys D).ι T' ∧
    GoodThinQ Y C c (F.sys D).T (F.sys D).R T' ∧ F.Forces q' D T'

/-- The set of those conditions, a member of `N`. -/
noncomputable def goodSet (F : TailFormR N K x Y C c) : ZFSet.{u} := ZFSet.sep F.GoodP F.Q.P

theorem goodSet_mem (F : TailFormR N K x Y C c) : F.goodSet ∈ N :=
  TransitiveModel.sep_mem_of_definable F.definable F.Q.P_mem

/-- Under the hypothesis of `TailGenericQ`, the good conditions are dense below `q₀`. -/
theorem goodSet_denseBelow (F : TailFormR N K x Y C c)
    (hyp : ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Countable I] (ι : I ↪ ℕ) (i₀ : I)
      (T : Tables I) (A : Activation T) (R : Reading I), FrozenSystem K ι i₀ T A R →
      ∃ T' : Tables I, K.tables ι T' ∧ GoodThinQ Y C c T R T') :
    F.Q.IsDenseBelow F.q₀ F.goodSet := by
  intro p hp hpq₀
  obtain ⟨q, hq, hqp, D, hD, hv⟩ := F.valid_dense p hp hpq₀
  obtain ⟨T', hT', hgood⟩ := hyp (F.sys D).I (F.sys D).ι (F.sys D).i₀ (F.sys D).T (F.sys D).A
    (F.sys D).R (F.frozen D hD)
  obtain ⟨q', hq', hq'q, hforces⟩ := F.thin q hq D hD hv T' hT' hgood.1 hgood.2.1
  exact ⟨q', ZFSet.mem_sep.mpr ⟨hq', D, hD, T', hT', hgood, hforces⟩, F.Q.le_trans hq'q hqp⟩

/-- **The density argument**, with frozen data as parameters: a `TailFormR` gives
`TailGenericQ`. -/
theorem tailGenericQ (F : TailFormR N K x Y C c) : TailGenericQ K x Y C c := by
  intro hyp
  obtain ⟨q', hq'H, hq'D, -⟩ :=
    F.generic.meets_denseBelow F.q₀_mem F.goodSet_mem (F.goodSet_denseBelow hyp)
  obtain ⟨-, D, hD, T', -, hgood, hforces⟩ := ZFSet.mem_sep.mp hq'D
  obtain ⟨g, hg, hval⟩ := F.generic_path q' D T' hD hq'H hforces
  exact ⟨(F.sys D).I, inferInstance, inferInstance, inferInstance, (F.sys D).ι, (F.sys D).i₀,
    (F.sys D).T, (F.sys D).A, (F.sys D).R, F.frozen D hD, T', hgood.goodThin, g, hg, hval⟩

end TailFormR

end E1154.CTM
