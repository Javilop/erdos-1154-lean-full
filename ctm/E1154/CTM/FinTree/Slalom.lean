/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver

Modified 2026 for Javilop/erdos-1154-lean-full (WP2): `sacksIter_slalom` of
DRMacIver/topology-by-example@bc1c08a `Forcing/Sacks/Localize.lean`, ported from Sacks forcing
to any `FinTreeIteration`. The slices are finite, without the bound `2 ^ (k ^ 3)`; the fusion is
`treeIter_fusion_meet` and the step is `treeIter_keep_predense_finite`.
-/
module

public import E1154.CTM.FinTree.LocalFinite
public import E1154.CTM.FinTree.ScheduleFusion
public import TopologyByExample.Forcing.Internal.Selector

/-!
# Finite slaloms for tree iterations with finite narrowing

`treeIter_slalom`: in a generic extension by the countable support iteration of a
`FinTreeIteration`, every function `f : ω → A` with `A ∈ M` is captured by a ground slalom
`Sl : ω → 𝒫^M(A)` with finite slices. The proof reads `f` below a fusion condition: at step `k`,
the conditions deciding `f(k)` are narrowed to a finite predense set by
`treeIter_keep_predense_finite`. This is the reading of names in §5.3 of the paper (paper
l. 737), without the table structure.

Reuse search (25 Dec 2026): topology-by-example proves this only for Sacks forcing, with a size
bound (`Sacks/Localize.lean`); its proof is ported with the bound and the index sets removed.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree

open TopologyByExample.Forcing.TreeIterFusion TransitiveModel TreeIterLocal

variable [FinTreeIteration.{u}]

/-- Finite slaloms: every `f : ω → A` of the extension is captured by a ground slalom with
finite slices. -/
theorem treeIter_slalom (M : CTM.{u}) {β : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (FinTreeIteration.spec M) hβ) G) {A f : ZFSet.{u}}
    (hA : A ∈ M.carrier)
    (hf : f ∈ funsIn (M.extend (csIterPoset M (FinTreeIteration.spec M) hβ) hG).carrier
      ZFSet.omega.{u} A) :
    ∃ Sl ∈ funsIn M.carrier ZFSet.omega.{u} (powersetIn M.carrier A),
      ∀ k : ℕ, apply f (zfNat.{u} k) ∈ apply Sl (zfNat.{u} k) ∧
        (apply Sl (zfNat.{u} k)).toSet.Finite := by
  let P := csIterPoset M (FinTreeIteration.spec M) hβ
  have hwM : ZFSet.omega.{u} ∈ M.carrier := omega_mem
  have h0M : (∅ : ZFSet.{u}) ∈ M.carrier := empty_mem M.carrier
  have hSeqs : finSeqs A ∈ M.carrier := finSeqs_mem_of_mem hA
  have hExtTM : TransitiveModel (M.extend P hG).carrier := (M.extend P hG).model
  obtain ⟨hfM, hfFunc⟩ := (mem_funsIn (M := (M.extend P hG).carrier)
    (subset_genericExtension P hG.one_mem hwM) (subset_genericExtension P hG.one_mem hA)).mp hf
  obtain ⟨τ, hτM, hτName, hτVal⟩ := hfM
  obtain ⟨φF, _, hφF⟩ := PureDelta0.isFunc.{u} 1 2 0
  let envF : ℕ → ZFSet.{u} := fun | 0 => τ | 1 => check ∅ ZFSet.omega.{u} | _ => check ∅ A
  have hEnvFM : ∀ i, envF i ∈ M.carrier := fun i => by
    rcases i with _ | _ | _
    · exact hτM
    · exact check_mem h0M hwM
    · exact check_mem h0M hA
  have hEnvFN : ∀ i, IsName P.P (envF i) := fun i => by
    rcases i with _ | _ | _
    · exact hτName
    · exact isName_check P.one_mem_P _
    · exact isName_check P.one_mem_P _
  have hRealF : Realize (M.extend P hG).carrier φF (val G ∘ envF) := by
    refine (hφF (M.extend P hG).carrier hExtTM.trans (val G ∘ envF)
      (fun i => ⟨_, hEnvFM i, hEnvFN i, rfl⟩)).mpr ?_
    have h0G : (∅ : ZFSet.{u}) ∈ G := hG.one_mem
    simpa only [Function.comp_apply, envF, val_check h0G, hτVal] using hfFunc
  obtain ⟨p, hpG, hpF⟩ := (truth_lemma hG φF hEnvFM hEnvFN).mp hRealF
  have hpP : p ∈ P.P := hG.subset hpG
  -- `Decides q n a`: `q` forces `(check n, check a) ∈ τ`.
  let Decides (q n a : ZFSet.{u}) : Prop :=
    ForcesMem P q (opairName P.one (check P.one n) (check P.one a)) τ
  have hDecDef : Definable3 M.carrier Decides := definable3_forcesPairMem_public P hτM
  -- `DenseInRan q n g`: conditions deciding `τ(n) = a` for some `a ∈ ran g` are dense below `q`.
  let DenseInRan (q n g : ZFSet.{u}) : Prop :=
    ∀ r ∈ P.P, P.Le r q → ∃ w ∈ P.P, P.Le w r ∧
      ∃ a ∈ A, (∃ x ∈ dom g, ZFSet.pair x a ∈ g) ∧ Decides w n a
  have hDenseInRanDef : DefinablePred M.carrier (fun ρ => DenseInRan (ρ 0) (ρ 1) (ρ 2)) :=
    DefinablePred.ball_const M.model.trans P.P_mem
      ((P.delta0_le 0 1).toDefinable.imp
        (DefinablePred.bex_const M.model.trans P.P_mem
          ((P.delta0_le 0 1).toDefinable.and
            (DefinablePred.bex_const M.model.trans hA
              ((PureDelta0.bex_dom 5 (PureDelta0.pair_mem 0 1 6)).toDefinablePred.and
                (hDecDef.reindex (fun | 0 => 1 | 1 => 4 | _ => 0)))))))
  let R (n q : ZFSet.{u}) : Prop := ∃ g ∈ finSeqs A, DenseInRan q n g
  have hR_def : Definable2 M.carrier R :=
    (DefinablePred.bex_const M.model.trans hSeqs
      (hDenseInRanDef.reindex (fun | 0 => 2 | 1 => 1 | _ => 0))).of_iff fun _ _ => by
        simp only [Function.comp_apply, envCons_zero, envCons_succ]
        exact Iff.rfl
  have hDense : ∀ v ∈ P.P, P.Le v p → ∃ q ∈ P.P, P.Le q v ∧ ∀ n ∈ ZFSet.omega.{u}, R n q := by
    intro v hvP hvp
    obtain ⟨q, hqv, hqR⟩ := treeIter_fusion_meet M hβ hvP hR_def
      (fun _ _ _ _ hrq ⟨g, hg, hD⟩ => ⟨g, hg, fun t htP htr => hD t htP (htr.trans hrq)⟩)
      (fun k u huv F hFdom => by
        let Dk := ZFSet.sep (fun w => ∃ a ∈ A, Decides w (zfNat.{u} k) a) P.P
        have hDk_mem : Dk ∈ M.carrier := sep_mem_of_definable
          ((DefinablePred.bex_const M.model.trans hA
            ((hDecDef.reindex (fun | 0 => 2 | 1 => 0 | _ => 1)).spec
              (M.model.trans hwM (zfNat_mem_omega k)))).of_iff fun _ _ => by
                simp only [Function.comp_apply, envCons_zero, envCons_succ]) P.P_mem
        have hDk_pred : IsPredenseBelow P Dk u := by
          intro r hru
          obtain ⟨H, hH, hrH⟩ := exists_generic M P hru.mem_left
          have hpH : p ∈ H := hH.upward hrH hpP ((hru.trans huv).trans hvp)
          have hFuncH : ZFSet.IsFunc ZFSet.omega.{u} A (val H τ) := by
            have hR := (truth_lemma hH φF hEnvFM hEnvFN).mpr ⟨p, hpH, hpF⟩
            have hR' := (hφF (M.extend P hH).carrier (M.extend P hH).model.trans (val H ∘ envF)
              (fun i => ⟨_, hEnvFM i, hEnvFN i, rfl⟩)).mp hR
            have h0H : (∅ : ZFSet.{u}) ∈ H := hH.one_mem
            simpa only [Function.comp_apply, envF, val_check h0H] using hR'
          let a := apply (val H τ) (zfNat.{u} k)
          have haA : a ∈ A := apply_mem_codomain hFuncH (zfNat_mem_omega k)
          have hPair : ZFSet.pair (zfNat.{u} k) a ∈ val H τ :=
            pair_apply_mem (isFunction_of_isFunc hFuncH)
              (dom_eq_of_isFunc hFuncH ▸ zfNat_mem_omega k)
          have hValOp : val H (opairName P.one (check P.one (zfNat.{u} k)) (check P.one a)) =
              ZFSet.pair (zfNat.{u} k) a := by
            rw [val_opairName hH.one_mem, val_check hH.one_mem, val_check hH.one_mem]
          obtain ⟨s, hsH, hsF⟩ := (truth_mem hH
            (opairName_mem P.one_mem (check_mem P.one_mem (M.model.trans hwM (zfNat_mem_omega k)))
              (check_mem P.one_mem (M.model.trans hA haA))) hτM
            (isName_opairName P.one_mem_P (isName_check P.one_mem_P _)
              (isName_check P.one_mem_P _)) hτName).mp (hValOp.symm ▸ hPair)
          obtain ⟨w, hwH, hwr, hws⟩ := hH.directed hrH hsH
          have hwDk : w ∈ Dk := ZFSet.mem_sep.mpr ⟨hH.subset hwH, a, haA, hsF.mono hws⟩
          exact ⟨w, hwDk, w, hH.subset hwH, hwr, .refl (hH.subset hwH)⟩
        obtain ⟨q, hqu, hkeep, g0, hg0, hg0Pred⟩ :=
          treeIter_keep_predense_finite M hβ huv.mem_left k F hFdom hDk_mem hDk_pred
        have hPickA : ∀ d ∈ ran g0, ∃ a ∈ A, Decides d (zfNat.{u} k) a := fun d hd =>
          (ZFSet.mem_sep.mp (mem_of_mem_ran_finSeqs hg0 hd)).2
        choose! aF haF haDec using hPickA
        let V : Set ZFSet.{u} := aF '' (ran g0).toSet
        have hVfin : V.Finite := (finite_ran_finSeqs hg0).image aF
        have hVA : ∀ a ∈ V, a ∈ A := by
          rintro _ ⟨d, hd, rfl⟩
          exact haF d hd
        obtain ⟨Hv, -, hHv⟩ := PartitionForcing.finite_mem hVfin fun a ha =>
          M.model.trans hA (hVA a ha)
        obtain ⟨g, hg, hgHv⟩ := exists_finSeq_ran (D := A) (H := Hv)
          (hVfin.subset fun a ha => (hHv a).mp ha) (fun a ha => hVA a ((hHv a).mp ha))
        have hDenseQ : DenseInRan q (zfNat.{u} k) g := by
          intro r _ hrq
          obtain ⟨d, hdE, w, hwP, hwr, hwd⟩ := hg0Pred r hrq
          have hran : aF d ∈ ran g := (hgHv _).mpr ((hHv _).mpr ⟨d, hdE, rfl⟩)
          obtain ⟨x, hx⟩ := mem_ran.mp hran
          exact ⟨w, hwP, hwr, aF d, haF d hdE, ⟨x, mem_dom.mpr ⟨_, hx⟩, hx⟩,
            (haDec d hdE).mono hwd⟩
        exact ⟨q, hqu, hkeep, g, hg, hDenseQ⟩)
    exact ⟨q, hqv.mem_left, hqv, hqR⟩
  have hAllDef : Definable1 M.carrier (fun q => ∀ n ∈ ZFSet.omega.{u}, R n q) :=
    DefinablePred.ball_const M.model.trans hwM hR_def
  obtain ⟨q, hqG, hqAll, -⟩ := hG.meets_definable_denseBelow hpG hAllDef hDense
  have hRanSubDef : DefinablePred M.carrier (fun ρ =>
      ∀ x ∈ dom (ρ 0), ∀ a ∈ A, ZFSet.pair x a ∈ ρ 0 → a ∈ ρ 2) :=
    ((PureDelta0.ball_dom 1 (PureDelta0.ball 1
      ((PureDelta0.pair_mem 1 0 3).imp (PureDelta0.mem 0 5)))).toDefinablePred.spec hA).of_iff
        fun _ _ => by simp only [envCons_zero, envCons_succ]
  have hSelBDef : Definable2 M.carrier (fun n B =>
      ∃ g ∈ finSeqs A,
        (∀ a ∈ B, ∃ x ∈ dom g, ZFSet.pair x a ∈ g) ∧
        (∀ x ∈ dom g, ∀ a ∈ A, ZFSet.pair x a ∈ g → a ∈ B) ∧
        DenseInRan q n g) :=
    (DefinablePred.bex_const M.model.trans hSeqs
      ((PureDelta0.ball 2 (PureDelta0.bex_dom 1 (PureDelta0.pair_mem 0 1 2))).toDefinablePred.and
        (hRanSubDef.and
          ((hDenseInRanDef.reindex (fun | 0 => 0 | 1 => 2 | _ => 1)).spec
            (M.model.trans P.P_mem (hG.subset hqG)))))).of_iff fun _ _ => by
      simp only [Function.comp_apply, envCons_zero, envCons_succ]
  obtain ⟨Sl, hSlM, hSlF, hSlSpec⟩ := exists_selector_of_definable hwM (powersetIn_mem hA)
    hSelBDef (fun n hn => by
      obtain ⟨g, hg, hDq⟩ := hqAll n hn
      have hgM : g ∈ M.carrier := M.model.trans hSeqs hg
      have hRanSub : ran g ⊆ A := fun y hy => mem_of_mem_ran_finSeqs hg hy
      exact ⟨ran g, (mem_powersetIn hA).mpr ⟨ran_mem hgM, hRanSub⟩, g, hg,
        fun a ha => let ⟨x, hxa⟩ := mem_ran.mp ha; ⟨x, mem_dom.mpr ⟨a, hxa⟩, hxa⟩,
        fun x _ a _ hxa => mem_ran.mpr ⟨x, hxa⟩, hDq⟩)
  refine ⟨Sl, (mem_funsIn hwM (powersetIn_mem hA)).mpr ⟨hSlM, hSlF⟩, fun k => ?_⟩
  obtain ⟨g, hg, hB1, hB2, hDq⟩ := hSlSpec (zfNat k) (zfNat_mem_omega k)
  have hgM : g ∈ M.carrier := M.model.trans hSeqs hg
  have hBeq : apply Sl (zfNat.{u} k) = ran g := ZFSet.ext fun a => by
    rw [mem_ran]
    exact ⟨fun ha => let ⟨x, _, hxa⟩ := hB1 a ha; ⟨x, hxa⟩,
      fun ⟨x, hxa⟩ => hB2 x (mem_dom.mpr ⟨a, hxa⟩) a
        (mem_of_mem_ran_finSeqs hg (mem_ran.mpr ⟨x, hxa⟩)) hxa⟩
  -- Meet the dense set `{ w ∈ P.P | ∃ a ∈ ran g, Decides w (zfNat k) a }` below `q ∈ G`.
  have hMeetDef : Definable1 M.carrier (fun w =>
      ∃ a ∈ A, (∃ x ∈ dom g, ZFSet.pair x a ∈ g) ∧ Decides w (zfNat.{u} k) a) :=
    (DefinablePred.bex_const M.model.trans hA
      (((PureDelta0.bex_dom 0 (PureDelta0.pair_mem 0 2 1)).toDefinablePred.spec hgM).and
        ((hDecDef.reindex (fun | 0 => 2 | 1 => 0 | _ => 1)).spec
          (M.model.trans hwM (zfNat_mem_omega k))))).of_iff fun _ _ => by
      simp only [Function.comp_apply, envCons_zero, envCons_succ]
  obtain ⟨w, hwG, ⟨a, _, ⟨x, _, hxa⟩, hwDec⟩, -⟩ :=
    hG.meets_definable_denseBelow hqG hMeetDef hDq
  have haA : a ∈ A := mem_of_mem_ran_finSeqs hg (mem_ran.mpr ⟨x, hxa⟩)
  have hPair : ZFSet.pair (zfNat.{u} k) a ∈ f := by
    have hValOp : val G (opairName P.one (check P.one (zfNat.{u} k)) (check P.one a)) =
        ZFSet.pair (zfNat.{u} k) a := by
      rw [val_opairName hG.one_mem, val_check hG.one_mem, val_check hG.one_mem]
    rw [← hτVal, ← hValOp]
    exact (truth_mem hG
      (opairName_mem P.one_mem (check_mem P.one_mem (M.model.trans hwM (zfNat_mem_omega k)))
        (check_mem P.one_mem (M.model.trans hA haA))) hτM
      (isName_opairName P.one_mem_P (isName_check P.one_mem_P _)
        (isName_check P.one_mem_P _)) hτName).mpr ⟨w, hwG, hwDec⟩
  have haEq : apply f (zfNat.{u} k) = a := apply_eq_of_mem (isFunction_of_isFunc hfFunc) hPair
  refine ⟨haEq ▸ (hBeq.symm ▸ mem_ran.mpr ⟨x, hxa⟩), ?_⟩
  rw [hBeq]
  exact finite_ran_finSeqs hg

end TopologyByExample.Forcing.FinTree
