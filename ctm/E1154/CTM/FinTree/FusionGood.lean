/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): ported from
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/FusionGood.lean` to the class
`FinTreeIteration` (see `E1154/CTM/FinTree/Basic.lean`), in the namespace
`TopologyByExample.Forcing.FinTree`; the mathematics is unchanged.
-/
module

public import E1154.CTM.FinTree.FusionInternal

/-!
# From a stage name to comparison in the full iteration

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree.TreeIterFusion

open TopologyByExample.Forcing.TreeIterFusion

/-- An allowed name which works in every generic containing the restrictions gives a
uniform coordinate value for common extensions in the full iteration. -/
theorem good_of_name {M : CTM.{u}} {κ : ZFSet.{u}} (S : CSIterSpec M κ)
    {α ξ R τ : ZFSet.{u}} (hα : α ∈ insert κ κ) (hξα : ξ ∈ α)
    (hR : R ⊆ (csIterPoset M S hα).P) (hξ : ξ ∈ κ)
    (hτ : τ ∈ (csIterStageQ M S hξ).B)
    (hname :
      let P := csIterPoset M S (ZFSet.mem_insert_of_mem _ hξ)
      let Q := csIterStageQ M S hξ
      ∀ (G : Set ZFSet.{u}) (hG : IsGeneric P G), (∀ p ∈ R, restrict p ξ ∈ G) →
        val G τ ∈ (Q.eval hG).P ∧
          ∀ p ∈ R, ξ ∈ dom p → (Q.eval hG).Le (val G τ) (val G (apply p ξ))) :
    Good (csIterPoset M S hα) R ξ τ := by
  intro r hr hres hb
  have hξ' : ξ ∈ insert κ κ := ZFSet.mem_insert_of_mem _ hξ
  let P := csIterPoset M S hξ'
  let Q := csIterStageQ M S hξ
  have hαM := csIter_mem_M S hα
  have hξM := csIter_mem_M S hξ'
  have hαo := csIter_isOrdinal S hα
  have hsub : ξ ⊆ α := hαo.isTransitive ξ hξα
  have hsucc : insert ξ ξ ∈ insert κ κ := by
    rcases ZFSet.IsOrdinal.mem_trichotomous (ZFSet.isOrdinal_succ (S.κ_ord.mem hξ))
      S.κ_ord with h | h | h
    · exact ZFSet.mem_insert_of_mem _ h
    · exact h ▸ ZFSet.mem_insert _ _
    rcases ZFSet.mem_insert_iff.mp h with heq | hk
    · exact (ZFSet.mem_irrefl κ (heq ▸ hξ)).elim
    exact (ZFSet.mem_irrefl κ (S.κ_ord.isTransitive.mem_trans hk hξ)).elim
  have hsα : insert ξ ξ ⊆ α := by
    intro x hx
    rcases ZFSet.mem_insert_iff.mp hx with rfl | hx
    · exact hξα
    exact hsub hx
  have hrP : r ∈ P.P := by
    rw [hres]
    exact csIterP_restrict_mem S (S.κ_ord.mem hξ) hξM hαM hr
  have hgen {G} (hG : IsGeneric P G) (hrG : r ∈ G) (p) (hp : p ∈ R) : restrict p ξ ∈ G := by
    have hpP : restrict p ξ ∈ P.P :=
      csIterP_restrict_mem S (S.κ_ord.mem hξ) hξM hαM (hR hp)
    exact hG.upward hrG hpP ((csIter_le_iff_of_mem S hξ' hα hsub hrP hpP).mp (hb p hp))
  have hτM := M.model.trans Q.B_mem hτ
  have hτF : ForcesMem P r τ Q.qP := by
    rw [forcesMem_iff_forall_generic M P hrP hτM Q.Q_P_mem (Q.B_names _ hτ) Q.Q_P_name]
    intro G hG hrG
    rw [← Q.eval_P hG]
    exact (hname G hG (hgen hG hrG)).1
  let u := insert (ZFSet.pair ξ τ) r
  obtain ⟨hu, hur, hut⟩ := csIter_succ_insert S hξ hsucc
    (mem_twoStepP.mpr ⟨hrP, hτ, hτF⟩)
  have huP : u ∈ (csIterPoset M S hα).P :=
    csIterP_mono S (csIter_mem_M S hsucc) hαM hsα hu
  have hurle : (csIterPoset M S hα).Le u r := by
    have h := csIter_le_restrict_self S hξ' hα hsub huP
    rw [show restrict u ξ = r from hur] at h
    exact h
  refine ⟨u, huP, hur.symm, ZFSet.mem_insert _ _, fun p hp => ?_⟩
  have hpF := ((mem_csIterP S hα).mp (hR hp)).2.1
  have hpS := (csIter_le_restrict_self S hsucc hα hsα (hR hp)).mem_right
  have hprev := (csIterPoset_le_iff S hα).mp (hurle.trans (hb p hp))
  refine (csIterPoset_le_iff S hα).mpr ⟨huP, hpS, fun γ hγ => ?_, fun γ hγα hγ => ?_⟩
  · rw [dom_restrict] at hγ
    obtain ⟨hγp, hγs⟩ := ZFSet.mem_inter.mp hγ
    rcases ZFSet.mem_insert_iff.mp hγs with rfl | hγξ
    · exact mem_dom.mpr ⟨_, ZFSet.mem_insert _ _⟩
    exact hprev.2.2.1 (by rw [dom_restrict]; exact ZFSet.mem_inter.mpr ⟨hγp, hγξ⟩)
  · rw [dom_restrict] at hγ
    obtain ⟨hγp, hγs⟩ := ZFSet.mem_inter.mp hγ
    rw [apply_restrict hpF hγp hγs]
    rcases ZFSet.mem_insert_iff.mp hγs with rfl | hγξ
    · rw [show restrict u γ = r from hur, show apply u γ = τ from hut]
      have hB := (((mem_csIterP S hα).mp (hR hp)).2.2.2.2 γ hγα hγp).1
      change ForcesMem P r (opairName P.one τ (apply p γ)) Q.qLe
      rw [forcesMem_iff_forall_generic M P hrP
        (opairName_mem P.one_mem hτM (M.model.trans Q.B_mem hB)) Q.Q_le_mem
        (isName_opairName P.one_mem_P (Q.B_names _ hτ) (Q.B_names _ hB)) Q.Q_le_name]
      intro G hG hrG
      rw [val_opairName hG.one_mem, ← Q.eval_le hG]
      exact (hname G hG (hgen hG hrG)).2 p hp hγp
    · have h := hprev.2.2.2 γ hγα
        (by rw [dom_restrict]; exact ZFSet.mem_inter.mpr ⟨hγp, hγξ⟩)
      rw [apply_restrict hpF hγp hγξ] at h
      exact h

end TopologyByExample.Forcing.FinTree.TreeIterFusion
