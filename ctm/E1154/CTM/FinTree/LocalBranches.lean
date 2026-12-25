/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): ported from
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/LocalBranches.lean` to the class
`FinTreeIteration` (see `E1154/CTM/FinTree/Basic.lean`), in the namespace
`TopologyByExample.Forcing.FinTree`; the mathematics is unchanged.
-/
module

public import E1154.CTM.FinTree.LocalSuccessor
public import E1154.CTM.FinTree.LocalKeep
public import TopologyByExample.Forcing.Proper.LaverDecision
public import E1154.CTM.FinTree.FusionMix

/-!
# Internal families of successful continuations

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree.TreeIterLocal

open TopologyByExample.Forcing.TreeIterFusion

variable [FinTreeIteration.{u}]

variable {M : CTM.{u}} {β δ ξ p q H : ZFSet.{u}}
  {hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)}
  {hδ : δ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)}

/-- An extension of p retaining level n on all coordinates in F. -/
def Protected (M : CTM.{u}) {β : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (n : ℕ) (F : Finset ZFSet.{u}) (p q : ZFSet.{u}) :=
  (csIterPoset M (FinTreeIteration.spec M) hβ).Le q p ∧
    ∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ F → TreeIterKeep M hξ (zfNat n) q p

theorem definable_protected (hp : p ∈ (csIterPoset M (FinTreeIteration.spec M) hβ).P)
    (n : ℕ) (F : Finset ZFSet.{u}) (hF : ∀ ξ ∈ F, ξ ∈ dom p) :
    Definable1 M.carrier (Protected M hβ n F p) := by
  classical
  let P := csIterPoset M (FinTreeIteration.spec M) hβ
  have hpM := M.model.trans P.P_mem hp
  induction F using Finset.induction_on with
  | empty =>
    have hl : Definable1 M.carrier (fun q ↦ P.Le q p) :=
      ((P.delta0_le 1 0).spec hpM).toDefinable
    exact hl.of_iff fun _ _ ↦ ⟨fun h ↦ ⟨h, by simp⟩, fun h ↦ h.1⟩
  | @insert ξ F _ ih =>
    have hd := hF ξ (Finset.mem_insert_self _ _)
    have hx := M.model.trans (dom_mem hpM) hd
    have hn : zfNat n ∈ M.carrier := M.model.trans TransitiveModel.omega_mem (zfNat_mem_omega n)
    have h := ((((definable_treeIterKeep M hβ).reindex
      (fun | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2)).spec hx).spec hn).spec hpM
    refine (h.and (ih fun η h ↦ hF η (Finset.mem_insert_of_mem h))).of_iff fun _ _ ↦ ?_
    constructor
    · rintro ⟨⟨hl, -, hk⟩, _, hh⟩
      refine ⟨hl, fun η hη hη' ↦ ?_⟩
      rcases Finset.mem_insert.mp hη' with rfl | he
      · exact hk hη
      exact hh _ hη he
    exact fun ⟨hl, hk⟩ ↦ ⟨⟨hl, hd, fun hξ ↦ hk _ hξ (Finset.mem_insert_self _ _)⟩, hl,
      fun _ hη h ↦ hk _ hη (Finset.mem_insert_of_mem h)⟩

/-- An initial condition is successful if it has a continuation protecting F
on which H is predense. -/
def branches (M : CTM.{u}) {β δ : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hδ : δ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (n : ℕ) (F : Finset ZFSet.{u}) (p H : ZFSet.{u}) :=
  let P := csIterPoset M (FinTreeIteration.spec M) hβ
  ZFSet.sep (fun a ↦ ∃ q ∈ P.P, a = restrict q δ ∧ Protected M hβ n F p q ∧
    IsPredenseBelow P H q) (csIterPoset M (FinTreeIteration.spec M) hδ).P

private theorem definable_branch (hδ : δ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hp : p ∈ (csIterPoset M (FinTreeIteration.spec M) hβ).P)
    (n : ℕ) (F : Finset ZFSet.{u}) (hF : ∀ ξ ∈ F, ξ ∈ dom p) (hH : H ∈ M.carrier) :
    Definable2 M.carrier (fun a q ↦ a = restrict q δ ∧ Protected M hβ n F p q ∧
      IsPredenseBelow (csIterPoset M (FinTreeIteration.spec M) hβ) H q) := by
  have hr := (Delta0Pred.isRestrict M.model.trans TransitiveModel.nonempty 2 0 1).spec
    (csIter_mem_M (FinTreeIteration.spec M) hδ)
  exact hr.toDefinable.and (((definable_protected hp n F hF).and
    (definable1_isPredenseBelow (csIterPoset M (FinTreeIteration.spec M) hβ) hH)).reindex (fun _ ↦ 1))

theorem branches_mem (hδ : δ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hp : p ∈ (csIterPoset M (FinTreeIteration.spec M) hβ).P)
    (n : ℕ) (F : Finset ZFSet.{u}) (hF : ∀ ξ ∈ F, ξ ∈ dom p) (hH : H ∈ M.carrier) :
    branches M hβ hδ n F p H ∈ M.carrier := by
  have h := DefinablePred.bex_const M.model.trans
    (csIterPoset M (FinTreeIteration.spec M) hβ).P_mem
    ((definable_branch hδ hp n F hF hH).reindex (fun | 0 => 1 | _ => 0))
  unfold branches
  refine TransitiveModel.sep_mem_of_definable ?_ (csIterPoset M (FinTreeIteration.spec M) hδ).P_mem
  exact h.of_iff fun _ _ ↦ Iff.rfl

/-- Uniformize continuations over a countable predense antichain of successful prefixes. -/
theorem mix_branches {r C : ZFSet.{u}} (hδβ : δ ⊆ β)
    (hp : p ∈ (csIterPoset M (FinTreeIteration.spec M) hβ).P)
    (hr : (csIterPoset M (FinTreeIteration.spec M) hδ).Le r (restrict p δ))
    (n : ℕ) (F : Finset ZFSet.{u}) (hF : ∀ ξ ∈ F, ξ ∈ dom p ∧ ξ ∉ δ)
    (hH : H ∈ M.carrier) (hC : C ∈ M.carrier) (hc : IsCountableIn M.carrier C)
    (ha : (csIterPoset M (FinTreeIteration.spec M) hδ).IsAntichain C)
    (hd : IsPredenseBelow (csIterPoset M (FinTreeIteration.spec M) hδ) C r)
    (hs : C ⊆ branches M hβ hδ n F p H) :
    ∃ q, Protected M hβ n F p q ∧ restrict q δ = r ∧
      IsPredenseBelow (csIterPoset M (FinTreeIteration.spec M) hβ) H q := by
  let P := csIterPoset M (FinTreeIteration.spec M) hβ
  obtain ⟨f, hf, hfun, h⟩ := Singular.select_rel hC P.P_mem
    (definable_branch hδ hp n F (fun ξ h ↦ (hF ξ h).1) hH)
    (fun a hx ↦ by
      have ha := hs hx
      unfold branches at ha
      exact (ZFSet.mem_sep.mp ha).2)
  have hspec (a) (ha : a ∈ C) :=
    h a _ (pair_apply_mem (isFunction_of_isFunc hfun) ((dom_eq_of_isFunc hfun).symm ▸ ha))
  obtain ⟨q, hq, hres, hk, hv⟩ := treeIter_mix M hδ hβ hδβ n F hF hp hr hC hc ha hd hf hfun
    (fun a h ↦ (hspec a h).1.symm) (fun a h ↦ (hspec a h).2.1.1)
    (fun a h ↦ (hspec a h).2.1.2)
  refine ⟨q, ⟨hq, hk⟩, hres, fun v hvq ↦ ?_⟩
  obtain ⟨a, ha, w, -, hwv, hwa⟩ := hv v hvq
  obtain ⟨b, hb, z, hz, hzw, hzb⟩ := (hspec a ha).2.2 w hwa
  exact ⟨b, hb, z, hz, hzw.trans hwv, hzb⟩

end TopologyByExample.Forcing.FinTree.TreeIterLocal
