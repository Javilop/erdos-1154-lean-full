/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): ported from
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/LocalProjection.lean` to the class
`FinTreeIteration` (see `E1154/CTM/FinTree/Basic.lean`), in the namespace
`TopologyByExample.Forcing.FinTree`; the mathematics is unchanged.
-/
module

public import E1154.CTM.FinTree.LocalBasic

/-!
# Projecting antichains to a generic initial segment

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree.TreeIterLocal

open TopologyByExample.Forcing.TreeIterFusion

variable [FinTreeIteration.{u}]

variable {M : CTM.{u}} {ξ : ZFSet.{u}} {hξ : ξ ∈ aleph2In M.carrier}
  {G : Set ZFSet.{u}} {p q r A : ZFSet.{u}}

/-- Compatibility at a generic last stage gives compatibility in the iteration. -/
theorem lift_compat (hG : IsGeneric (prev M hξ) G)
    (hp : p ∈ (succPoset M hξ).P) (hd : ξ ∈ dom p) (hg : restrict p ξ ∈ G)
    (hq : q ∈ (succPoset M hξ).P) (hd' : ξ ∈ dom q) (hg' : restrict q ξ ∈ G)
    (hc : ((stage M hξ).eval hG).Compat (val G (apply p ξ)) (val G (apply q ξ))) :
    (succPoset M hξ).Compat p q := by
  obtain ⟨v, hv, hvp, hvq⟩ := hc
  obtain ⟨σ, hσ, rfl, t, ht, hσt⟩ := allowed hG hv
  obtain ⟨s, hs, hsp, hfp⟩ := force_order hG hp hd hg hσ hvp
  obtain ⟨s', hs', hsq, hfq⟩ := force_order hG hq hd' hg' hσ hvq
  obtain ⟨a, ha, has, has'⟩ := hG.directed hs hs'
  obtain ⟨r, hr, hra, hrt⟩ := hG.directed ha ht
  obtain ⟨hw, hwr, hwσ⟩ := csIter_succ_insert (FinTreeIteration.spec M) hξ (succ_mem M hξ)
    (mem_twoStepP.mpr ⟨hG.subset hr, hσ, hσt.mono hrt⟩)
  have hdw : ξ ∈ dom (insert (ZFSet.pair ξ σ) r) := mem_dom.mpr ⟨_, ZFSet.mem_insert _ _⟩
  refine ⟨_, hw, order_of_last hw hp hdw ?_ ?_, order_of_last hw hq hdw ?_ ?_⟩
  · rw [hwr]
    exact (hra.trans has).trans hsp
  · rw [hwr, hwσ]
    exact hfp.mono (hra.trans has)
  · rw [hwr]
    exact (hra.trans has').trans hsq
  rw [hwr, hwσ]
  exact hfq.mono (hra.trans has')

/-- Restrictions of common strengthenings of p with elements of A. -/
def projected (M : CTM.{u}) {ξ : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier)
    (p A : ZFSet.{u}) :=
  ZFSet.sep (fun r ↦ ∃ w ∈ (succPoset M hξ).P, r = restrict w ξ ∧
    (succPoset M hξ).Le w p ∧ ∃ a ∈ A, (succPoset M hξ).Le w a) (prev M hξ).P

theorem projected_mem (hp : p ∈ (succPoset M hξ).P) (hA : A ∈ M.carrier) :
    projected M hξ p A ∈ M.carrier := by
  let R := succPoset M hξ
  have ht := M.model.trans
  have hn := TransitiveModel.nonempty (M := M.carrier)
  have hξM := ht (FinTreeIteration.spec M).κ_mem hξ
  have hpM := ht R.P_mem hp
  have h := ((Delta0Pred.bex_const ht R.P_mem
    ((Delta0Pred.isRestrict ht hn 0 2 3).and
      ((R.delta0_le 0 1).and (Delta0Pred.bex_const ht hA (R.delta0_le 1 0))))).spec hpM).spec hξM
  exact TransitiveModel.sep_mem_of_definable
    (h.toDefinable.of_iff fun _ _ ↦ Iff.rfl) (prev M hξ).P_mem

/-- Predensity of A below p implies density of the projections below the prefix of p. -/
theorem projected_dense (hp : p ∈ (succPoset M hξ).P)
    (hd : IsPredenseBelow (succPoset M hξ) A p) :
    (prev M hξ).IsDenseBelow (restrict p ξ) (projected M hξ p A) := by
  intro r hr hrp
  obtain ⟨-, hres, hv, -⟩ := csIterConcat_props (FinTreeIteration.spec M)
    (ZFSet.mem_insert_of_mem _ hξ) (succ_mem M hξ) (fun _ h ↦ ZFSet.mem_insert_of_mem _ h)
    hr hp hrp
  obtain ⟨a, ha, w, hw, hwv, hwa⟩ := hd _ hv
  have hle := csIter_le_restrict (FinTreeIteration.spec M) (ZFSet.mem_insert_of_mem _ hξ)
    (succ_mem M hξ) hwv
  rw [hres] at hle
  exact ⟨_, ZFSet.mem_sep.mpr ⟨hle.mem_left, w, hw, rfl, hwv.trans hv, a, ha, hwa⟩, hle⟩

omit [FinTreeIteration.{u}] in
/-- If a generic misses an internal set, it contains a condition incompatible with the set. -/
theorem avoid {N : Set ZFSet.{u}} [TransitiveModel N] {P : ForcingPoset N}
    (hG : IsGeneric P G) (hr : r ∈ G) (hA : A ∈ N) (hm : ∀ a ∈ A, a ∉ G) :
    ∃ s ∈ G, P.Le s r ∧ ∀ a ∈ A, P.Incompat s a := by
  have ht := TransitiveModel.trans (M := N)
  have h : Definable1 N (fun s ↦ (∃ a ∈ A, P.Le s a) ∨ ∀ a ∈ A, P.Incompat s a) :=
    ((Delta0Pred.bex_const ht hA (P.delta0_le 1 0)).or
      (Delta0Pred.ball_const ht hA (P.delta0_incompat 1 0))).toDefinable
  obtain ⟨s, hs, hh, hle⟩ := hG.meets_definable_denseBelow hr h fun t ht _ ↦ by
    by_cases he : ∃ a ∈ A, P.Compat t a
    · obtain ⟨a, ha, w, hw, hwt, hwa⟩ := he
      exact ⟨w, hw, hwt, .inl ⟨a, ha, hwa⟩⟩
    exact ⟨t, ht, .refl ht, .inr fun a ha hc ↦ he ⟨a, ha, hc⟩⟩
  rcases hh with ⟨a, ha, hsa⟩ | h
  · exact (hm _ ha (hG.upward hs hsa.mem_right hsa)).elim
  exact ⟨s, hs, hle, h⟩

/-- A common extension in the generic fibre gives compatibility of the evaluated entries. -/
theorem eval_compat (hG : IsGeneric (prev M hξ) G)
    (hd : ξ ∈ dom p) (hd' : ξ ∈ dom q)
    (hrp : (succPoset M hξ).Le r p) (hrq : (succPoset M hξ).Le r q)
    (hr : restrict r ξ ∈ G) :
    ((stage M hξ).eval hG).Compat (val G (apply p ξ)) (val G (apply q ξ)) := by
  have h := eval_order hG hrp hd hr
  exact ⟨_, h.mem_left, h, eval_order hG hrq hd' hr⟩

/-- Every tree below an evaluated entry is represented by a stronger condition in
the same generic fibre. -/
theorem lift_tree (hG : IsGeneric (prev M hξ) G)
    (hp : p ∈ (succPoset M hξ).P) (hd : ξ ∈ dom p) (hg : restrict p ξ ∈ G)
    {v : ZFSet.{u}} (hv : ((stage M hξ).eval hG).Le v (val G (apply p ξ))) :
    ∃ q, (succPoset M hξ).Le q p ∧ restrict q ξ ∈ G ∧ val G (apply q ξ) = v := by
  obtain ⟨σ, hσ, rfl, t, ht, hσt⟩ := allowed hG hv.mem_left
  obtain ⟨s, hs, hsp, hfp⟩ := force_order hG hp hd hg hσ hv
  obtain ⟨r, hr, hrs, hrt⟩ := hG.directed hs ht
  obtain ⟨hw, hwr, hwσ⟩ := csIter_succ_insert (FinTreeIteration.spec M) hξ (succ_mem M hξ)
    (mem_twoStepP.mpr ⟨hG.subset hr, hσ, hσt.mono hrt⟩)
  have hdw : ξ ∈ dom (insert (ZFSet.pair ξ σ) r) := mem_dom.mpr ⟨_, ZFSet.mem_insert _ _⟩
  refine ⟨_, order_of_last (hξ := hξ) hw hp hdw ?_ ?_, ?_, ?_⟩
  · rw [hwr]
    exact hrs.trans hsp
  · rw [hwr, hwσ]
    exact hfp.mono hrs
  · rwa [hwr]
  rw [hwσ]

end TopologyByExample.Forcing.FinTree.TreeIterLocal
