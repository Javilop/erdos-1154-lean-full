/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): ported from
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/LocalBasic.lean` to the class
`FinTreeIteration` (see `E1154/CTM/FinTree/Basic.lean`), in the namespace
`TopologyByExample.Forcing.FinTree`; the mathematics is unchanged.
-/
module

public import E1154.CTM.FinTree.FusionStage

/-!
# Evaluating a successor stage in the tree iteration

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree.TreeIterLocal

open TopologyByExample.Forcing.TreeIterFusion

variable [FinTreeIteration.{u}]

variable (M : CTM.{u}) {ξ : ZFSet.{u}}

omit [FinTreeIteration.{u}] in
/-- An ordinal strictly below the length of the iteration has an available successor stage. -/
theorem succ_mem (hξ : ξ ∈ aleph2In M.carrier) :
    insert ξ ξ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier) := by
  have ho := isOrdinal_aleph2In (M := M.carrier)
  rcases ZFSet.IsOrdinal.mem_trichotomous (ZFSet.isOrdinal_succ (ho.mem hξ)) ho with h | h | h
  · exact ZFSet.mem_insert_of_mem _ h
  · exact h ▸ ZFSet.mem_insert _ _
  rcases ZFSet.mem_insert_iff.mp h with heq | hk
  · exact (ZFSet.mem_irrefl _ (heq ▸ hξ)).elim
  exact (ZFSet.mem_irrefl _ (ho.isTransitive.mem_trans hk hξ)).elim

/-- The initial segment forcing at ξ. -/
abbrev prev (hξ : ξ ∈ aleph2In M.carrier) :=
  csIterPoset M (FinTreeIteration.spec M) (ZFSet.mem_insert_of_mem _ hξ)

/-- The successor forcing through ξ. -/
abbrev succPoset (hξ : ξ ∈ aleph2In M.carrier) :=
  csIterPoset M (FinTreeIteration.spec M) (succ_mem M hξ)

/-- Names for the iterand at ξ. -/
abbrev stage (hξ : ξ ∈ aleph2In M.carrier) := csIterStageQ M (FinTreeIteration.spec M) hξ

variable {M} {hξ : ξ ∈ aleph2In M.carrier} {G : Set ZFSet.{u}}
  {p q r σ : ZFSet.{u}}

/-- An active last coordinate is represented by an allowed name. -/
theorem last_mem (hp : p ∈ (succPoset M hξ).P) (hd : ξ ∈ dom p) :
    apply p ξ ∈ (stage M hξ).B :=
  (((mem_csIterP (FinTreeIteration.spec M) (succ_mem M hξ)).mp hp).2.2.2.2 ξ
    (ZFSet.mem_insert _ _) hd).1

/-- Evaluate membership in the last iterand. -/
theorem eval_last (hG : IsGeneric (prev M hξ) G)
    (hp : p ∈ (succPoset M hξ).P) (hd : ξ ∈ dom p) (hg : restrict p ξ ∈ G) :
    val G (apply p ξ) ∈ ((stage M hξ).eval hG).P := by
  let Q := stage M hξ
  have hb := last_mem hp hd
  rw [Q.eval_P hG]
  exact (truth_mem hG (M.model.trans Q.B_mem hb) Q.Q_P_mem
    (Q.B_names _ hb) Q.Q_P_name).mpr ⟨_, hg,
      (((mem_csIterP (FinTreeIteration.spec M) (succ_mem M hξ)).mp hp).2.2.2.2 ξ
        (ZFSet.mem_insert _ _) hd).2⟩

/-- Evaluate the order in the last iterand. -/
theorem eval_order (hG : IsGeneric (prev M hξ) G)
    (h : (succPoset M hξ).Le q p) (hd : ξ ∈ dom p) (hg : restrict q ξ ∈ G) :
    ((stage M hξ).eval hG).Le (val G (apply q ξ)) (val G (apply p ξ)) := by
  let P := prev M hξ
  let Q := stage M hξ
  obtain ⟨hq, hp, hs, he⟩ := (csIterPoset_le_iff (FinTreeIteration.spec M) (succ_mem M hξ)).mp h
  have hb := last_mem (hξ := hξ) hp hd
  have hc := last_mem (hξ := hξ) hq (hs hd)
  have hval := (truth_mem hG
    (opairName_mem P.one_mem (M.model.trans Q.B_mem hc) (M.model.trans Q.B_mem hb))
    Q.Q_le_mem (isName_opairName P.one_mem_P (Q.B_names _ hc) (Q.B_names _ hb))
    Q.Q_le_name).mpr ⟨_, hg, he ξ (ZFSet.mem_insert _ _) hd⟩
  rw [val_opairName hG.one_mem, ← Q.eval_le hG] at hval
  exact hval

/-- A tree in the interpreted poset can be represented by an allowed name. -/
theorem allowed (hG : IsGeneric (prev M hξ) G) {v : ZFSet.{u}}
    (hv : v ∈ ((stage M hξ).eval hG).P) :
    ∃ σ ∈ (stage M hξ).B, val G σ = v ∧
      ∃ r ∈ G, ForcesMem (prev M hξ) r σ (stage M hξ).qP := by
  let P := prev M hξ
  let Q := stage M hξ
  obtain ⟨μ, hm, hn, he⟩ := (M.extend P hG).model.trans (Q.eval hG).P_mem hv
  obtain ⟨t, htG, ht⟩ := (truth_mem hG hm Q.Q_P_mem hn Q.Q_P_name).mp
    (by rw [← Q.eval_P hG, he]; exact hv)
  obtain ⟨σ, hσ, heq⟩ := Q.B_full t (hG.subset htG) μ hm hn ht
  have hσv := ((truth_eq hG (M.model.trans Q.B_mem hσ) hm (Q.B_names σ hσ) hn).mpr
    ⟨t, htG, heq⟩).trans he
  refine ⟨σ, hσ, hσv, (truth_mem hG (M.model.trans Q.B_mem hσ) Q.Q_P_mem
    (Q.B_names σ hσ) Q.Q_P_name).mp ?_⟩
  rw [← Q.eval_P hG, hσv]
  exact hv

/-- Force the comparison of two last entries at a stronger initial condition. -/
theorem force_order (hG : IsGeneric (prev M hξ) G)
    (hp : p ∈ (succPoset M hξ).P) (hd : ξ ∈ dom p) (hg : restrict p ξ ∈ G)
    (hσ : σ ∈ (stage M hξ).B)
    (h : ((stage M hξ).eval hG).Le (val G σ) (val G (apply p ξ))) :
    ∃ r ∈ G, (prev M hξ).Le r (restrict p ξ) ∧
      ForcesMem (prev M hξ) r (opairName ∅ σ (apply p ξ)) (stage M hξ).qLe := by
  let P := prev M hξ
  let Q := stage M hξ
  have hb := last_mem hp hd
  obtain ⟨s, hs, hf⟩ := (truth_mem hG
    (opairName_mem P.one_mem (M.model.trans Q.B_mem hσ) (M.model.trans Q.B_mem hb))
    Q.Q_le_mem (isName_opairName P.one_mem_P (Q.B_names _ hσ) (Q.B_names _ hb))
    Q.Q_le_name).mp (by rw [val_opairName hG.one_mem, ← Q.eval_le hG]; exact h)
  obtain ⟨r, hr, hrp, hrs⟩ := hG.directed hg hs
  exact ⟨r, hr, hrp, hf.mono hrs⟩

/-- The successor order amounts to the initial segment order and a forced comparison
of the last entries when both are active. -/
theorem order_of_last (hq : q ∈ (succPoset M hξ).P) (hp : p ∈ (succPoset M hξ).P)
    (hd : ξ ∈ dom q) (hr : (prev M hξ).Le (restrict q ξ) (restrict p ξ))
    (hf : ForcesMem (prev M hξ) (restrict q ξ) (opairName ∅ (apply q ξ) (apply p ξ))
      (stage M hξ).qLe) : (succPoset M hξ).Le q p := by
  let S := FinTreeIteration.spec M
  have hs : ξ ⊆ insert ξ ξ := fun _ h ↦ ZFSet.mem_insert_of_mem _ h
  have hξ' := ZFSet.mem_insert_of_mem (aleph2In M.carrier) hξ
  have he := (csIter_le_iff_of_mem S hξ' (succ_mem M hξ) hs hr.mem_left hr.mem_right).mpr hr
  have hprev := (csIterPoset_le_iff S (succ_mem M hξ)).mp
    ((csIter_le_restrict_self S hξ' (succ_mem M hξ) hs hq).trans he)
  have hp' := (mem_csIterP S (succ_mem M hξ)).mp hp
  refine (csIterPoset_le_iff S (succ_mem M hξ)).mpr
    ⟨hq, hp, fun γ hγ ↦ ?_, fun γ hγα hγ ↦ ?_⟩
  · rcases ZFSet.mem_insert_iff.mp (hp'.2.2.1 hγ) with rfl | hγξ
    · exact hd
    exact hprev.2.2.1 (by rw [dom_restrict]; exact ZFSet.mem_inter.mpr ⟨hγ, hγξ⟩)
  rcases ZFSet.mem_insert_iff.mp hγα with rfl | hγξ
  · exact hf
  have h := hprev.2.2.2 γ (ZFSet.mem_insert_of_mem _ hγξ)
    (by rw [dom_restrict]; exact ZFSet.mem_inter.mpr ⟨hγ, hγξ⟩)
  rw [apply_restrict hp'.2.1 hγ hγξ] at h
  exact h

end TopologyByExample.Forcing.FinTree.TreeIterLocal
