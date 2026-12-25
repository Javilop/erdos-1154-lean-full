/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): ported from
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/FusionMixCondition.lean` to the class
`FinTreeIteration` (see `E1154/CTM/FinTree/Basic.lean`), in the namespace
`TopologyByExample.Forcing.FinTree`; the mathematics is unchanged.
-/
module

public import E1154.CTM.FinTree.FusionMixFunction

/-!
# Reading mixed names on a generic branch

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree.TreeIterMix

open TopologyByExample.Forcing.TreeIterFusion

variable [FinTreeIteration.{u}]

variable {M : CTM.{u}} {δ β p r A f q : ZFSet.{u}}
  {hδ : δ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)}
  {hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)}
  (H : Data M hδ hβ p r A f)
  (Q : Selected M δ β r A f q)

include H Q

open CSIter (ordinal_subset restrict_self)

/-- Below any restriction of the mixture, following an antichain member
enforces the associated continuation up to that restriction. -/
theorem Data.below_branch {γ a v : ZFSet.{u}}
    (hγ : γ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hsub : γ ⊆ β) (ha : a ∈ A)
     (hv : (csIterPoset M (FinTreeIteration.spec M) hγ).Le v (restrict q γ))
    (hva : (csIterPoset M (FinTreeIteration.spec M) hγ).Le v a) :
    (csIterPoset M (FinTreeIteration.spec M) hγ).Le v (restrict (apply f a) γ) := by
  let S := FinTreeIteration.spec M
  obtain ⟨_, he, hl, hle'⟩ := csIterConcat_props S hγ hβ hsub hv.mem_left (H.core.valid Q) hv
  have haS := (mem_csIterP S hδ).mp (H.ha.1 ha)
  have hle := csIter_le_restrict S hδ hγ hva
  rw [restrict_self haS.2.1 haS.2.2.1] at hle
  have hh : (csIterPoset M S hδ).Le (restrict (csIterConcat v γ q) δ) a := by
    have ht := csIter_le_restrict S hδ hβ hle'
    exact ht.trans hle
  have h := csIter_le_restrict S hγ hβ (H.core.below_branch Q hl ha hh)
  rw [he] at h
  exact h

/-- Evaluation of an active prescription on the selected branch. -/
theorem Data.agrees {ξ a : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier)
    (hξq : ξ ∈ dom q) (hd : ξ ∉ δ) {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (FinTreeIteration.spec M) (ZFSet.mem_insert_of_mem _ hξ)) G)
    (ha : a ∈ A) (haG : a ∈ G) (hfaG : restrict (apply f a) ξ ∈ G)
    (hξf : ξ ∈ dom (apply f a)) :
    val G (apply q ξ) = val G (apply (apply f a) ξ) := by
  let S := FinTreeIteration.spec M
  let B := csIterStageQ M S hξ
  have hs := (mem_csIterP S hβ).mp (H.hle a ha).mem_left
  obtain ⟨hqB, hall⟩ := (CSIterMix.mixed_iff S hξ).mp (Q.mixed ξ hξq hd)
  obtain ⟨hfB, hm⟩ := hs.2.2.2.2 ξ (hs.2.2.1 hξf) hξf
  obtain ⟨w, hw, hwa, hwf⟩ := hG.directed haG hfaG
  have hpa := pair_apply_mem (isFunction_of_isFunc H.hfun)
    ((dom_eq_of_isFunc H.hfun).symm ▸ ha)
  have he := (hall w (hG.subset hw)).2 a ha _ hfB
    ⟨_, mem_ran.mpr ⟨_, hpa⟩, hpa, pair_apply_mem hs.2.1 hξf⟩ hwa (hm.mono hwf)
  exact (truth_eq hG (M.model.trans B.B_mem hqB) (M.model.trans B.B_mem hfB)
    (B.B_names _ hqB) (B.B_names _ hfB)).mpr ⟨_, hw, he⟩

/-- A generic containing a prefix of the mixed function also contains the corresponding
prefix of a continuation on one of the antichain branches. -/
theorem Data.branch_in_generic {ξ : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier) (hne : ξ ∉ δ)
    (hξβ : ξ ∈ β)
    {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (FinTreeIteration.spec M) (ZFSet.mem_insert_of_mem _ hξ)) G)
    (hqG : restrict q ξ ∈ G) :
    ∃ a ∈ A, a ∈ G ∧ restrict (apply f a) ξ ∈ G := by
  let S := FinTreeIteration.spec M
  let P := csIterPoset M S hδ
  have hδξ := ordinal_subset S hδ hξ hne
  have hξ' := ZFSet.mem_insert_of_mem (aleph2In M.carrier) hξ
  have hrG : r ∈ G := by
    have h := csIter_le_restrict_self S hδ hξ' hδξ (hG.subset hqG)
    rw [restrict_restrict_of_subset hδξ, Q.res] at h
    exact hG.upward hqG h.mem_right h
  have hK := csIter_generic_restrict S hδ hξ' hδξ hG
  let E := ZFSet.sep (fun w => ∃ a ∈ A, P.Le w a) P.P
  have hEM : E ∈ M.carrier := TransitiveModel.sep_mem_of_definable
    ((Delta0Pred.bex_const M.model.trans H.hA (P.delta0_le 1 0)).toDefinable.of_iff
      fun _ _ => Iff.rfl) P.P_mem
  have hed : P.IsDenseBelow r E := fun u _ hu => by
    obtain ⟨a, ha, w, hw, hwu, hwa⟩ := H.hd u hu
    exact ⟨w, ZFSet.mem_sep.mpr ⟨hw, a, ha, hwa⟩, hwu⟩
  obtain ⟨w, hwK, hwE, _⟩ := hK.meets_denseBelow ⟨H.hr.mem_left, hrG⟩ hEM hed
  obtain ⟨_, a, ha, hwa⟩ := ZFSet.mem_sep.mp hwE
  have haG : a ∈ G := (hK.upward hwK (H.ha.1 ha) hwa).2
  obtain ⟨v, hvG, hvq, hva⟩ := hG.directed hqG haG
  have hle := H.below_branch Q hξ' ((csIter_isOrdinal S hβ).isTransitive _ hξβ) ha hvq hva
  exact ⟨a, ha, haG, hG.upward hvG hle.mem_right hle⟩

end TopologyByExample.Forcing.FinTree.TreeIterMix
