/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): ported from
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/LocalFibre.lean` to the class
`FinTreeIteration` (see `E1154/CTM/FinTree/Basic.lean`), in the namespace
`TopologyByExample.Forcing.FinTree`; the mathematics is unchanged.
-/
module

public import E1154.CTM.FinTree.LocalProjection

/-!
# Internal antichains on the last stage of an iteration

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
  {G : Set ZFSet.{u}} {p A C : ZFSet.{u}}

/-- Partial evaluation graph, restricted to values in C. -/
def graph (G : Set ZFSet.{u}) (ξ A C : ZFSet.{u}) :=
  ZFSet.pairSep (fun a v ↦ restrict a ξ ∈ G ∧ v = val G (apply a ξ)) A C

omit [FinTreeIteration.{u}] in
theorem mem_graph {a v : ZFSet.{u}} :
    ZFSet.pair a v ∈ graph G ξ A C ↔
      a ∈ A ∧ v ∈ C ∧ restrict a ξ ∈ G ∧ v = val G (apply a ξ) := by
  constructor
  · intro h
    obtain ⟨_, ha, _, hv, he, hs⟩ := ZFSet.mem_pairSep.mp h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨ha, hv, hs⟩
  exact fun ⟨ha, hv, h⟩ ↦ ZFSet.mem_pairSep.mpr ⟨_, ha, _, hv, rfl, h⟩

/-- The evaluation graph belongs to the initial extension, even though the
function evaluating arbitrary names is external. -/
theorem graph_mem (hG : IsGeneric (prev M hξ) G)
    (hA : A ∈ M.carrier) (hs : A ⊆ (succPoset M hξ).P)
    (hd : ∀ a ∈ A, ξ ∈ dom a) (hC : C ∈ (M.extend _ hG).carrier) :
    graph G ξ A C ∈ (M.extend _ hG).carrier := by
  let P := prev M hξ
  let Q := stage M hξ
  let N := (M.extend P hG).carrier
  have : TransitiveModel N := (M.extend P hG).model
  have ht := TransitiveModel.trans (M := N)
  have hn := TransitiveModel.nonempty (M := N)
  obtain ⟨E, hEM, hEN, hEval⟩ := exists_evalGraph_name P Q.B_mem
  have hE : val G E ∈ N := ⟨E, hEM, hEN, rfl⟩
  have hΓ : genericSet P G ∈ N := genericSet_mem_genericExtension P hG.toIsFilter
  have hB : Q.B ∈ N := subset_genericExtension P hG.one_mem Q.B_mem
  have hx : ξ ∈ N := subset_genericExtension P hG.one_mem
    (M.model.trans (FinTreeIteration.spec M).κ_mem hξ)
  let R (a v) := (∃ r ∈ genericSet P G, r = restrict a ξ) ∧
    ∃ σ ∈ Q.B, ZFSet.pair ξ σ ∈ a ∧ ZFSet.pair σ v ∈ val G E
  have hdR : Definable2 N R :=
    (((Delta0Pred.bex_const ht hΓ (Delta0Pred.isRestrict ht hn 2 1 0)).and
      (Delta0Pred.bex_const ht hB ((Delta0Pred.pair_mem ht hn 1 0 2).and
        (Delta0Pred.pair_mem_const ht hn hE 0 3)))).spec hx).toDefinable
  have he : graph G ξ A C = ZFSet.pairSep R A C := by
    ext z
    rw [graph, ZFSet.mem_pairSep, ZFSet.mem_pairSep]
    refine exists_congr fun a ↦ and_congr_right fun ha ↦ exists_congr fun v ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have hf := ((mem_csIterP (FinTreeIteration.spec M) (succ_mem M hξ)).mp (hs ha)).2.1
    constructor
    · rintro ⟨hg, rfl⟩
      have hb := last_mem (hs ha) (hd a ha)
      exact ⟨⟨_, (mem_genericSet hG.subset).mpr hg, rfl⟩, _, hb, pair_apply_mem hf (hd a ha),
        (hEval hG.one_mem _).mpr ⟨_, hb, Q.B_names _ hb, rfl⟩⟩
    rintro ⟨⟨_, hg, rfl⟩, σ, _, hσ, hv⟩
    obtain rfl := apply_eq_of_mem hf hσ
    obtain ⟨η, _, _, he⟩ := (hEval hG.one_mem _).mp hv
    exact ⟨(mem_genericSet hG.subset).mp hg, (ZFSet.pair_inj.mp he).2.trans
      (congrArg (val G) (ZFSet.pair_inj.mp he).1.symm)⟩
  rw [he]
  exact TransitiveModel.pairSep_mem hdR (subset_genericExtension P hG.one_mem hA) hC

/-- The active members of A evaluated at the final coordinate. -/
def fibre (hG : IsGeneric (prev M hξ) G) (A : ZFSet.{u}) :=
  ran (graph G ξ A ((stage M hξ).eval hG).P)

theorem mem_fibre (hG : IsGeneric (prev M hξ) G)
    (hs : A ⊆ (succPoset M hξ).P) (hd : ∀ a ∈ A, ξ ∈ dom a) {v : ZFSet.{u}} :
    v ∈ fibre hG A ↔ ∃ a ∈ A, restrict a ξ ∈ G ∧ v = val G (apply a ξ) := by
  constructor
  · intro hv
    obtain ⟨a, ha⟩ := mem_ran.mp hv
    obtain ⟨ha, _, he⟩ := mem_graph.mp ha
    exact ⟨a, ha, he⟩
  rintro ⟨a, ha, hg, rfl⟩
  exact mem_ran.mpr ⟨_, mem_graph.mpr ⟨ha, eval_last hG (hs ha) (hd a ha) hg, hg, rfl⟩⟩

theorem fibre_mem (hG : IsGeneric (prev M hξ) G)
    (hA : A ∈ M.carrier) (hs : A ⊆ (succPoset M hξ).P)
    (hd : ∀ a ∈ A, ξ ∈ dom a) : fibre hG A ∈ (M.extend _ hG).carrier :=
  ran_mem (graph_mem hG hA hs hd ((stage M hξ).eval hG).P_mem)

theorem fibre_antichain (hG : IsGeneric (prev M hξ) G)
    (ha : (succPoset M hξ).IsAntichain A) (hd : ∀ a ∈ A, ξ ∈ dom a) :
    ((stage M hξ).eval hG).IsAntichain (fibre hG A) := by
  constructor
  · intro v hv
    obtain ⟨a, hx, hg, rfl⟩ := (mem_fibre hG ha.1 hd).mp hv
    exact eval_last hG (ha.1 hx) (hd a hx) hg
  intro v hv w hw hne hc
  obtain ⟨a, haA, hg, rfl⟩ := (mem_fibre hG ha.1 hd).mp hv
  obtain ⟨b, hb, hg', rfl⟩ := (mem_fibre hG ha.1 hd).mp hw
  exact ha.2 a haA b hb (fun he ↦ hne (by rw [he]))
    (lift_compat hG (ha.1 haA) (hd a haA) hg (ha.1 hb) (hd b hb) hg' hc)

theorem fibre_predense (hG : IsGeneric (prev M hξ) G)
    (hp : p ∈ (succPoset M hξ).P) (hdp : ξ ∈ dom p) (hgp : restrict p ξ ∈ G)
    (hA : A ∈ M.carrier) (hs : A ⊆ (succPoset M hξ).P) (hd : ∀ a ∈ A, ξ ∈ dom a)
    (hpred : IsPredenseBelow (succPoset M hξ) A p) :
    IsPredenseBelow ((stage M hξ).eval hG) (fibre hG A) (val G (apply p ξ)) := by
  intro v hv
  obtain ⟨q, hq, hg, rfl⟩ := lift_tree hG hp hdp hgp hv
  have hqA : IsPredenseBelow (succPoset M hξ) A q := fun r hr ↦ hpred r (hr.trans hq)
  obtain ⟨r, hr, hrD, _⟩ := hG.meets_denseBelow hg (projected_mem hq.mem_left hA)
    (projected_dense hq.mem_left hqA)
  obtain ⟨-, w, -, rfl, hwq, a, ha, hwa⟩ := ZFSet.mem_sep.mp hrD
  have hag := csIter_le_restrict (FinTreeIteration.spec M) (ZFSet.mem_insert_of_mem _ hξ)
    (succ_mem M hξ) hwa
  have hdq := ((csIterPoset_le_iff (FinTreeIteration.spec M) (succ_mem M hξ)).mp hq).2.2.1 hdp
  exact ⟨_, (mem_fibre hG hs hd).mpr ⟨a, ha, hG.upward hr hag.mem_right hag, rfl⟩,
    eval_compat hG hdq (hd a ha) hwq hwa hr⟩

/-- A countable set in the fibre pulls back to a countable set of active indices. -/
theorem countable_dom (hG : IsGeneric (prev M hξ) G)
    (hA : A ∈ M.carrier) (ha : (succPoset M hξ).IsAntichain A)
    (hd : ∀ a ∈ A, ξ ∈ dom a)
    (hC : C ∈ (M.extend _ hG).carrier) (hc : IsCountableIn (M.extend _ hG).carrier C) :
    IsCountableIn (M.extend _ hG).carrier (dom (graph G ξ A C)) := by
  have hm := graph_mem hG hA ha.1 hd hC
  refine isCountableIn_of_hasInjectionIn (dom_mem hm) hC ⟨_, hm, ⟨?_, ?_⟩, ?_⟩ hc
  · intro z hz
    obtain ⟨a, haA, v, hv, rfl, h⟩ := ZFSet.mem_pairSep.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨mem_dom.mpr ⟨_, mem_graph.mpr ⟨haA, hv, h⟩⟩, hv⟩
  · intro a haA
    obtain ⟨v, hv⟩ := mem_dom.mp haA
    have hm := mem_graph.mp hv
    exact ⟨v, hv, fun w hw ↦ (mem_graph.mp hw).2.2.2.trans hm.2.2.2.symm⟩
  intro a _ b _ v _ hv hw
  obtain ⟨haA, -, hg, rfl⟩ := mem_graph.mp hv
  obtain ⟨hb, -, hg', he⟩ := mem_graph.mp hw
  by_contra hne
  exact ha.2 a haA b hb hne (lift_compat hG (ha.1 haA) (hd a haA) hg
    (ha.1 hb) (hd b hb) hg' (by
      rw [he]
      exact .of_le (.refl (eval_last hG (ha.1 hb) (hd b hb) hg'))))

end TopologyByExample.Forcing.FinTree.TreeIterLocal
