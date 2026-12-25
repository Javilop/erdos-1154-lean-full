/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): ported from
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/FusionStage.lean` to the class
`FinTreeIteration` (see `E1154/CTM/FinTree/Basic.lean`), in the namespace
`TopologyByExample.Forcing.FinTree`; the mathematics is unchanged.
-/
module

public import TopologyByExample.Forcing.TreeIteration.FusionSequence
public import E1154.CTM.FinTree.Basic

/-!
# A stage name for countable support tree fusion

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree

open TopologyByExample.Forcing.TreeIterFusion

variable [FinTreeIteration.{u}]

/-- At coordinate `ξ`, the restriction of the stronger condition forces an
`n`-extension of the two active trees. -/
def TreeIterKeep (M : CTM.{u}) {ξ : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier)
    (n p' p : ZFSet.{u}) : Prop :=
  let P := csIterPoset M (FinTreeIteration.spec M) (ZFSet.mem_insert_of_mem _ hξ)
  ∀ (G : Set ZFSet.{u}) (hG : IsGeneric P G), restrict p' ξ ∈ G →
    FinTreeIteration.leAt (M.extend P hG).carrier n (val G (apply p' ξ)) (val G (apply p ξ))

namespace TreeIterFusion

omit [FinTreeIteration.{u}] in
/-- Elements of the range of an internal sequence are precisely its standard terms. -/
theorem mem_sequence_range {seq C p : ZFSet.{u}} (hF : ZFSet.IsFunc ZFSet.omega C seq) :
    p ∈ ran seq ↔ ∃ i : ℕ, p = apply seq (zfNat i) := by
  constructor
  · intro hp
    obtain ⟨n, hn⟩ := mem_ran.mp hp
    obtain ⟨i, rfl⟩ := mem_omega_iff.mp (ZFSet.pair_mem_prod.mp (hF.1 hn)).1
    exact ⟨i, (apply_eq_of_mem (isFunction_of_isFunc hF) hn).symm⟩
  · rintro ⟨i, rfl⟩
    exact mem_ran.mpr ⟨_, pair_apply_mem (isFunction_of_isFunc hF)
      ((dom_eq_of_isFunc hF).symm ▸ zfNat_mem_omega i)⟩

/-- The stage name can be fixed uniformly for all generics containing the sequence
of restricted conditions. -/
theorem stage (M : CTM.{u}) {α seq ξ : ZFSet.{u}}
    (hα : α ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hM : seq ∈ M.carrier)
    (hF : ZFSet.IsFunc ZFSet.omega (csIterPoset M (FinTreeIteration.spec M) hα).P seq)
    (hdesc : ∀ n ∈ ZFSet.omega, (csIterPoset M (FinTreeIteration.spec M) hα).Le
      (apply seq (insert n n)) (apply seq n))
    (hξ : ξ ∈ aleph2In M.carrier) (i : ℕ) (hi : ξ ∈ dom (apply seq (zfNat i)))
    (N : ℕ) (hkeep : ∀ n ≥ N, TreeIterKeep M hξ (zfNat n)
      (apply seq (zfNat (n + 1))) (apply seq (zfNat n))) :
    let P := csIterPoset M (FinTreeIteration.spec M) (ZFSet.mem_insert_of_mem _ hξ)
    let Q := csIterStageQ M (FinTreeIteration.spec M) hξ
    ∃ τ ∈ Q.B, ∀ (G : Set ZFSet.{u}) (hG : IsGeneric P G),
      (∀ p ∈ ran seq, restrict p ξ ∈ G) →
      val G τ ∈ (Q.eval hG).P ∧
        ∀ p ∈ ran seq, ξ ∈ dom p → (Q.eval hG).Le (val G τ) (val G (apply p ξ)) := by
  let S := FinTreeIteration.spec M
  let P := csIterPoset M S (ZFSet.mem_insert_of_mem _ hξ)
  let Q := csIterStageQ M S hξ
  let p (n : ℕ) := apply seq (zfNat n)
  let A := ZFSet.sep (fun σ => ZFSet.pair ξ σ ∈ ZFSet.sUnion (ran seq)) Q.B
  have hξM := csIter_mem_M S (ZFSet.mem_insert_of_mem _ hξ)
  have hAM : A ∈ M.carrier := TransitiveModel.sep_mem_of_definable
    ((((Delta0Pred.pair_mem_const M.model.trans TransitiveModel.nonempty
      (TransitiveModel.sUnion_mem (ran_mem hM)) 0 1).spec hξM).toDefinable).of_iff
        fun _ _ => Iff.rfl) Q.B_mem
  obtain ⟨τ, hτ, hτspec⟩ := Q.lowerBound_name M P hAM (fun _ h => (ZFSet.mem_sep.mp h).1)
  refine ⟨τ, hτ, fun G hG hres => ⟨(hτspec G hG).1, ?_⟩⟩
  have hp (n : ℕ) : p n ∈ (csIterPoset M S hα).P := apply_mem_codomain hF (zfNat_mem_omega n)
  have hξα := ((mem_csIterP S hα).mp (hp i)).2.2.1 hi
  have hGres (n) : restrict (p n) ξ ∈ G :=
    hres _ ((mem_sequence_range hF).mpr ⟨n, rfl⟩)
  have hB (n) (hn : ξ ∈ dom (p n)) : apply (p n) ξ ∈ Q.B :=
    (((mem_csIterP S hα).mp (hp n)).2.2.2.2 ξ hξα hn).1
  let t (n) := val G (apply (p n) ξ)
  have htree (n) (hn : ξ ∈ dom (p n)) : t n ∈ (Q.eval hG).P := by
    rw [Q.eval_P hG]
    exact (truth_mem hG (M.model.trans Q.B_mem (hB n hn)) Q.Q_P_mem
      (Q.B_names _ (hB n hn)) Q.Q_P_name).mpr ⟨_, hGres n,
        (((mem_csIterP S hα).mp (hp n)).2.2.2.2 ξ hξα hn).2⟩
  have hle (m n : ℕ) (hmn : m ≤ n) : (csIterPoset M S hα).Le (p n) (p m) := by
    induction n, hmn using Nat.le_induction with
    | base => exact ForcingPoset.Le.refl (hp m)
    | succ k _ ih => exact (hdesc _ (zfNat_mem_omega k)).trans ih
  have hactive {m n : ℕ} (hmn : m ≤ n) (hm : ξ ∈ dom (p m)) : ξ ∈ dom (p n) :=
    ((csIterPoset_le_iff S hα).mp (hle m n hmn)).2.2.1 hm
  have horder (m n : ℕ) (hmn : m ≤ n) (hm : ξ ∈ dom (p m)) :
      (Q.eval hG).Le (t n) (t m) := by
    have hn := hactive hmn hm
    have hforce := ((csIterPoset_le_iff S hα).mp (hle m n hmn)).2.2.2 ξ hξα hm
    have hval := (truth_mem hG
      (opairName_mem P.one_mem (M.model.trans Q.B_mem (hB n hn))
        (M.model.trans Q.B_mem (hB m hm))) Q.Q_le_mem
      (isName_opairName P.one_mem_P (Q.B_names _ (hB n hn)) (Q.B_names _ (hB m hm)))
      Q.Q_le_name).mpr ⟨_, hGres n, hforce⟩
    rw [val_opairName hG.one_mem, ← Q.eval_le hG] at hval
    exact hval
  let K := max i N
  have htail (k) (hk : K ≤ k) : ξ ∈ dom (p k) :=
    hactive ((le_max_left i N).trans hk) hi
  obtain ⟨T, hTM, hTF, hT⟩ := interpretedSequence M P Q hG hM hF hξM K (fun k hk =>
    ⟨((mem_csIterP S hα).mp (hp k)).2.1, htail k hk, hB k (htail k hk),
      htree k (htail k hk)⟩)
  let MG := (M.extend P hG).carrier
  have : TransitiveModel MG := (M.extend P hG).model
  have hQ : Q.eval hG = FinTreeIteration.poset MG := FinTreeIteration.eval M hξ hG
  have hQP := congrArg ForcingPoset.P hQ
  have hTL : ZFSet.IsFunc ZFSet.omega (FinTreeIteration.poset MG).P T := hQP ▸ hTF
  have hstep (x) (hx : x ∈ ZFSet.omega) :
      FinTreeIteration.leAt MG x (apply T (insert x x)) (apply T x) := by
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hx
    change FinTreeIteration.leAt MG _ (apply T (zfNat (n + 1))) _
    rw [hT, hT]
    rcases le_or_gt K n with hn | hn
    · rw [max_eq_left (hn.trans (Nat.le_succ _)), max_eq_left hn]
      exact hkeep n ((le_max_right i N).trans hn) G hG (hGres (n + 1))
    · rw [max_eq_right (Nat.succ_le_of_lt hn), max_eq_right hn.le]
      exact FinTreeIteration.refl (hQP ▸ htree K (htail K le_rfl))
  obtain ⟨v, hv, hvle⟩ := FinTreeIteration.fusion hTM hTL hstep
  have hvQ : v ∈ (Q.eval hG).P := hQP.symm ▸ hv
  have hvA (σ) (hσ : σ ∈ A) : (Q.eval hG).Le v (val G σ) := by
    obtain ⟨r, hr, hpr⟩ := ZFSet.mem_sUnion.mp (ZFSet.mem_sep.mp hσ).2
    obtain ⟨n, rfl⟩ := (mem_sequence_range hF).mp hr
    have hn : ξ ∈ dom (p n) := mem_dom.mpr ⟨σ, hpr⟩
    rw [← apply_eq_of_mem ((mem_csIterP S hα).mp (hp n)).2.1 hpr]
    refine ForcingPoset.Le.trans ?_ (horder n (max n K) (le_max_left _ _) hn)
    have hl := hvle _ (zfNat_mem_omega n)
    rw [hT] at hl
    rw [hQ]
    exact FinTreeIteration.le hl
  intro r hr hξr
  obtain ⟨n, rfl⟩ := (mem_sequence_range hF).mp hr
  exact (hτspec G hG).2 ⟨v, hvQ, hvA⟩ _ (ZFSet.mem_sep.mpr ⟨hB n hξr,
    ZFSet.mem_sUnion.mpr ⟨_, hr, pair_apply_mem ((mem_csIterP S hα).mp (hp n)).2.1 hξr⟩⟩)

end TreeIterFusion

end TopologyByExample.Forcing.FinTree
