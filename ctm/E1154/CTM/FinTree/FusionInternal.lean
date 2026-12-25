/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): ported from
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/FusionInternal.lean` to the class
`FinTreeIteration` (see `E1154/CTM/FinTree/Basic.lean`), in the namespace
`TopologyByExample.Forcing.FinTree`; the mathematics is unchanged.
-/
module

public import TopologyByExample.Forcing.Layer026
public import E1154.CTM.FinTree.FusionStage
public import TopologyByExample.Forcing.Iteration.Support

/-!
# Internal choice of coordinates for a common extension

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree.TreeIterFusion

open TopologyByExample.Forcing.TreeIterFusion

variable {M : Set ZFSet.{u}} [TransitiveModel M]

/-- A condition extends each member of the family restricted to the specified length. -/
def Below (P : ForcingPoset M) (R ξ r : ZFSet.{u}) : Prop :=
  ∀ p ∈ R, P.Le r (restrict p ξ)

/-- A coordinate value works uniformly for every common extension of the prefixes.
The witness `u` may have further coordinates. -/
def Good (P : ForcingPoset M) (R ξ τ : ZFSet.{u}) : Prop :=
  ∀ r ∈ P.P, r = restrict r ξ → Below P R ξ r →
    ∃ u ∈ P.P, r = restrict u ξ ∧ ZFSet.pair ξ τ ∈ u ∧ Below P R (insert ξ ξ) u

private theorem definable_below (P : ForcingPoset M) {R : ZFSet.{u}} (hR : R ∈ M)
    (i j : ℕ) : DefinablePred M (fun ρ => Below P R (ρ i) (ρ j)) := by
  have ht := TransitiveModel.trans (M := M)
  have hn := TransitiveModel.nonempty (M := M)
  have h := DefinablePred.ball_const ht hR
    (DefinablePred.ex ((Delta0Pred.isRestrict ht hn 1 (i + 2) 0).toDefinable.and
      (P.delta0_le (j + 2) 0).toDefinable))
  refine h.of_iff fun ρ hρ => ?_
  simp only [envCons_zero, envCons_succ]
  refine ⟨fun hex p hp => ?_, fun h p hp =>
    ⟨_, restrict_mem (ht hR hp) (hρ i), rfl, h p hp⟩⟩
  obtain ⟨_, _, rfl, hle⟩ := hex p hp
  exact hle

private theorem definable_good (P : ForcingPoset M) {R : ZFSet.{u}} (hR : R ∈ M) :
    Definable2 M (Good P R) := by
  have ht := TransitiveModel.trans (M := M)
  have hn := TransitiveModel.nonempty (M := M)
  have h := DefinablePred.ball_const ht P.P_mem
    ((Delta0Pred.isRestrict ht hn 0 1 0).toDefinable.imp
      ((definable_below P hR 1 0).imp
        (DefinablePred.bex_const ht P.P_mem
          ((Delta0Pred.isRestrict ht hn 0 2 1).toDefinable.and
            ((Delta0Pred.pair_mem ht hn 2 3 0).toDefinable.and
              (DefinablePred.ex ((Delta0Pred.isSucc ht hn 3 0).toDefinable.and
                (definable_below P hR 0 1))))))))
  refine h.of_iff fun ρ hρ => ?_
  simp only [envCons_zero, envCons_succ]
  refine ⟨fun hex r hr hres hb => ?_, fun hg r hr hres hb => ?_⟩
  · obtain ⟨u, hu, hru, hp, _, _, rfl, hu'⟩ := hex r hr hres hb
    exact ⟨u, hu, hru, hp, hu'⟩
  · obtain ⟨u, hu, hru, hp, hu'⟩ := hg r hr hres hb
    exact ⟨u, hu, hru, hp, _, TransitiveModel.insert_mem (hρ 0) (hρ 0), rfl, hu'⟩

/-- Uniformize the coordinate choices in the model. Values occurring in conditions,
together with the empty set for vacuous requirements, suffice to bound all choices. -/
theorem choose (P : ForcingPoset M) {R D : ZFSet.{u}} (hR : R ∈ M) (hD : D ∈ M)
    (hex : ∀ ξ ∈ D, ∃ τ, Good P R ξ τ) :
    ∃ q ∈ M, IsFunction q ∧ dom q = D ∧ ∀ ξ ∈ D, Good P R ξ (apply q ξ) := by
  let Y := insert (∅ : ZFSet.{u}) (ran (ZFSet.sUnion P.P))
  have hY : Y ∈ M := TransitiveModel.insert_mem (TransitiveModel.empty_mem M)
    (ran_mem (TransitiveModel.sUnion_mem P.P_mem))
  have hbounded (ξ) (hξ : ξ ∈ D) : ∃ τ ∈ Y, Good P R ξ τ := by
    obtain ⟨τ, hg⟩ := hex ξ hξ
    by_cases h : ∃ r ∈ P.P, r = restrict r ξ ∧ Below P R ξ r
    · obtain ⟨r, hr, hres, hb⟩ := h
      obtain ⟨u, hu, _, hp, _⟩ := hg r hr hres hb
      exact ⟨τ, ZFSet.mem_insert_of_mem _ (mem_ran.mpr
        ⟨_, ZFSet.mem_sUnion.mpr ⟨u, hu, hp⟩⟩), hg⟩
    exact ⟨∅, ZFSet.mem_insert _ _, fun r hr hres hb => (h ⟨r, hr, hres, hb⟩).elim⟩
  obtain ⟨q, hq, hf, hg⟩ := Singular.select_rel hD hY (definable_good P hR) hbounded
  exact ⟨q, hq, isFunction_of_isFunc hf, dom_eq_of_isFunc hf, fun ξ hξ => hg ξ _
    (pair_apply_mem (isFunction_of_isFunc hf) ((dom_eq_of_isFunc hf).symm ▸ hξ))⟩

export CSIter (support_countable)

end TopologyByExample.Forcing.FinTree.TreeIterFusion
