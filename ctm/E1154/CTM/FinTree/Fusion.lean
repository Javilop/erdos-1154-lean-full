/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): ported from
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/Fusion.lean` to the class
`FinTreeIteration` (see `E1154/CTM/FinTree/Basic.lean`), in the namespace
`TopologyByExample.Forcing.FinTree`; the mathematics is unchanged.
-/
module

public import E1154.CTM.FinTree.FusionAssembly
public import E1154.CTM.FinTree.FusionStage

/-!
# Fusion in the countable support iteration of tree forcing

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree

open TopologyByExample.Forcing.TreeIterFusion

variable [FinTreeIteration.{u}]

open TreeIterFusion

/-- A descending internal sequence admits a lower bound if every active coordinate
eventually satisfies the corresponding tree fusion condition. The support of the lower
bound is exactly the union of all supports in the sequence. -/
theorem treeIterFusion (M : CTM.{u}) {α seq : ZFSet.{u}}
    (hα : α ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hM : seq ∈ M.carrier)
    (hF : ZFSet.IsFunc ZFSet.omega (csIterPoset M (FinTreeIteration.spec M) hα).P seq)
    (hdesc : ∀ n ∈ ZFSet.omega, (csIterPoset M (FinTreeIteration.spec M) hα).Le
      (apply seq (insert n n)) (apply seq n))
    (hkeep : ∀ ξ (hξ : ξ ∈ aleph2In M.carrier) (i : ℕ), ξ ∈ dom (apply seq (zfNat i)) →
      ∃ N : ℕ, ∀ n ≥ N, TreeIterKeep M hξ (zfNat n)
        (apply seq (zfNat (n + 1))) (apply seq (zfNat n))) :
    ∃ q ∈ (csIterPoset M (FinTreeIteration.spec M) hα).P, dom q = dom (ZFSet.sUnion (ran seq)) ∧
      ∀ n ∈ ZFSet.omega, (csIterPoset M (FinTreeIteration.spec M) hα).Le q (apply seq n) := by
  let S := FinTreeIteration.spec M
  have hR : ran seq ⊆ (csIterPoset M S hα).P := by
    intro p hp
    obtain ⟨i, rfl⟩ := (mem_sequence_range hF).mp hp
    exact apply_mem_codomain hF (zfNat_mem_omega i)
  have hc := support_countable hM hF (fun p hp => ((mem_csIterP S hα).mp (hR hp)).2.2.2.1)
  have hg (ξ) (hξD : ξ ∈ dom (ZFSet.sUnion (ran seq))) :
      ∃ τ, Good (csIterPoset M S hα) (ran seq) ξ τ := by
    obtain ⟨σ, hσ⟩ := mem_dom.mp hξD
    obtain ⟨p, hp, hpr⟩ := ZFSet.mem_sUnion.mp hσ
    have hξα := ((mem_csIterP S hα).mp (hR hp)).2.2.1 (mem_dom.mpr ⟨σ, hpr⟩)
    have hξ := csIter_subset_kappa S hα hξα
    obtain ⟨i, rfl⟩ := (mem_sequence_range hF).mp hp
    have hi := mem_dom.mpr ⟨_, hpr⟩
    obtain ⟨N, hN⟩ := hkeep ξ hξ i hi
    obtain ⟨τ, hτ, hτspec⟩ := TreeIterFusion.stage M hα hM hF hdesc hξ i hi N hN
    exact ⟨τ, good_of_name S hα hξα hR hξ hτ hτspec⟩
  obtain ⟨q, hq, hd, hle⟩ := assemble S hα (ran_mem hM) hR hc hg
  exact ⟨q, hq, hd, fun n hn => hle _ (mem_ran.mpr ⟨_, pair_apply_mem (isFunction_of_isFunc hF)
    ((dom_eq_of_isFunc hF).symm ▸ hn)⟩)⟩

/-- The usual fusion criterion with increasing sets of protected coordinates. Neither
finiteness nor internality of those sets is required for this implication. -/
theorem treeIterFusion_of_cover (M : CTM.{u}) {α seq : ZFSet.{u}}
    (hα : α ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hM : seq ∈ M.carrier)
    (hF : ZFSet.IsFunc ZFSet.omega (csIterPoset M (FinTreeIteration.spec M) hα).P seq)
    (hdesc : ∀ n ∈ ZFSet.omega, (csIterPoset M (FinTreeIteration.spec M) hα).Le
      (apply seq (insert n n)) (apply seq n))
    (D : ℕ → Set ZFSet.{u}) (hmono : Monotone D)
    (hcover : ∀ (i : ℕ) ξ, ξ ∈ dom (apply seq (zfNat i)) → ∃ m, ξ ∈ D m)
    (hkeep : ∀ n ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ D n →
      ξ ∈ dom (apply seq (zfNat n)) → TreeIterKeep M hξ (zfNat n)
        (apply seq (zfNat (n + 1))) (apply seq (zfNat n))) :
    ∃ q ∈ (csIterPoset M (FinTreeIteration.spec M) hα).P, dom q = dom (ZFSet.sUnion (ran seq)) ∧
      ∀ n ∈ ZFSet.omega, (csIterPoset M (FinTreeIteration.spec M) hα).Le q (apply seq n) := by
  refine treeIterFusion M hα hM hF hdesc (fun ξ hξ i hi => ?_)
  obtain ⟨m, hm⟩ := hcover i ξ hi
  refine ⟨max i m, fun n hn => hkeep n ξ hξ (hmono ((le_max_right _ _).trans hn) hm) ?_⟩
  have hin : i ≤ n := (le_max_left _ _).trans hn
  clear hn
  induction n, hin using Nat.le_induction with
  | base => exact hi
  | succ k _ ih =>
    exact ((csIterPoset_le_iff (FinTreeIteration.spec M) hα).mp
      (hdesc _ (zfNat_mem_omega k))).2.2.1 ih

end TopologyByExample.Forcing.FinTree
