/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): ported from
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/LocalKeep.lean` to the class
`FinTreeIteration` (see `E1154/CTM/FinTree/Basic.lean`), in the namespace
`TopologyByExample.Forcing.FinTree`; the mathematics is unchanged.
-/
module

public import E1154.CTM.FinTree.LocalUniform

/-!
# Joint definability of the tree iteration fusion requirement

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree

open TopologyByExample.Forcing.TreeIterFusion

variable [FinTreeIteration.{u}]

open TreeIterLocal

/-- Where the variables of the forcing relation go: the condition, the two names, the two
fixed checks, the level and the four auxiliary checks. -/
private def keepMap : ℕ → ℕ
  | 0 => 7
  | 1 => 9
  | 2 => 10
  | 3 => 0
  | 4 => 1
  | 5 => 6
  | 6 => 2
  | 7 => 3
  | 8 => 4
  | _ => 5

private theorem definable_params {M : Set ZFSet.{u}} [TransitiveModel M]
    (R : ForcingPoset M) (φ : ZFFormula) :
    DefinablePred M (fun ρ ↦ Forces R φ (ρ 0) (params (ρ 1) (ρ 2) (ρ 3))) := by
  have h0 := TransitiveModel.empty_mem M
  have hw := check_mem h0 (TransitiveModel.omega_mem (M := M))
  have hf := check_mem h0 (finSeqs_mem_of_mem (TransitiveModel.omega_mem (M := M)))
  have ha (i : ℕ) := check_mem h0 (FinTreeIteration.aux_mem M i)
  have hf' := ((((((((definable_forces R φ).reindex keepMap).spec hw).spec hf).spec (ha 0)).spec
    (ha 1)).spec (ha 2)).spec (ha 3))
  have hc := (definable2_check h0).reindex (fun | 0 => 2 | _ => 0)
  refine (DefinablePred.ex (hc.and hf')).of_iff fun ρ hρ ↦ ?_
  constructor
  · rintro ⟨c, -, hc, h⟩
    change c = check ∅ (ρ 1) at hc
    subst c
    refine (iff_of_eq (congrArg (Forces R φ (ρ 0)) ?_)).mp h
    funext i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  intro h
  refine ⟨_, check_mem h0 (hρ 1), rfl, (iff_of_eq (congrArg (Forces R φ (ρ 0)) ?_)).mpr h⟩
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

/-- In a fixed iteration, the active-coordinate preservation test below a
condition is jointly definable in the coordinate, level and both conditions. -/
theorem definable_treeIterKeep (M : CTM.{u}) {β : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) :
    DefinablePred M.carrier (fun ρ ↦ (csIterPoset M (FinTreeIteration.spec M) hβ).Le (ρ 2) (ρ 3) ∧
      ρ 0 ∈ dom (ρ 3) ∧
      ∀ hξ : ρ 0 ∈ aleph2In M.carrier, TreeIterKeep M hξ (ρ 1) (ρ 2) (ρ 3)) := by
  let S := FinTreeIteration.spec M
  let R := csIterPoset M S hβ
  have ht := M.model.trans
  have hn := TransitiveModel.nonempty (M := M.carrier)
  obtain ⟨φ, hφ⟩ := uniform_formula M hβ
  have h := (R.delta0_le 2 3).toDefinable.and
    ((Delta0Pred.mem_dom ht hn 0 3).toDefinable.and
      (DefinablePred.ex ((Delta0Pred.isRestrict ht hn 3 1 0).toDefinable.and
        (DefinablePred.ex ((Delta0Pred.pair_mem ht hn 2 0 4).toDefinable.and
          (DefinablePred.ex ((Delta0Pred.pair_mem ht hn 3 0 6).toDefinable.and
            ((definable_params R φ).reindex (fun | 0 => 2 | 1 => 4 | 2 => 1 | _ => 0)))))))))
  refine h.of_iff fun ρ hρ ↦ and_congr_right fun hl ↦ and_congr_right fun hd ↦ ?_
  have hp := (mem_csIterP S hβ).mp (ForcingPoset.Le.mem_right hl)
  have hq := (mem_csIterP S hβ).mp (ForcingPoset.Le.mem_left hl)
  have hξ := csIter_subset_kappa S hβ (hp.2.2.1 hd)
  have hdq := ((csIterPoset_le_iff S hβ).mp hl).2.2.1 hd
  have he := hφ _ hξ _ (hρ 1) _ _ hl hd
  simp only [envCons_zero, envCons_succ, Function.comp_apply]
  constructor
  · rintro ⟨_, -, rfl, _, -, hs, _, -, ht, h⟩ _
    obtain rfl := apply_eq_of_mem hq.2.1 hs
    obtain rfl := apply_eq_of_mem hp.2.1 ht
    exact he.mp h
  exact fun h ↦ ⟨_, restrict_mem (hρ 2) (hρ 0), rfl, _, apply_mem (hρ 2) (hρ 0),
    pair_apply_mem hq.2.1 hdq, _, apply_mem (hρ 3) (hρ 0), pair_apply_mem hp.2.1 hd, he.mpr (h hξ)⟩

end TopologyByExample.Forcing.FinTree
