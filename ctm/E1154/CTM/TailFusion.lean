import E1154.CTM.TailValid
import E1154.CTM.TailDefinable

/-!
# The fusion limit of §5.3 (step 3): conditions with ground tables (WP3b)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 "Fusion and tables", l. 737-812): the
conditions in table form (`ValidW`, `TailValid.lean`) are dense below every condition and form a
ground-definable set.

This file proves:

* `treeTab_forces`, `bitsTab_forces`: a fixed tree or bits table reads its values iff a forcing
  statement holds, by one formula for all coordinates (as WP2's `treeRead_forces`,
  `bitsRead_forces`, with the table fixed instead of existentially quantified);
* `definable_treeTab`, `definable_bitsTab`: the table predicates of `ValidW` are definable over
  `M`;
* `validW_iff`: `ValidW` with the values of its three ground functions written as pairs of their
  graphs (`ValidB`);
* `definable_validW`: the conditions with ground tables form a definable set.

Search record (26 Dec 2026): WP2's `TailDefinable` (`tree_body_iff`, `bits_body_iff`,
`definable_treeRead`, `definable_bitsRead`, `definable_activated`, `coord_data`, `coord_lt`) is
the template and is used as it is; topology-by-example `Layer003`/`Layer004` (`DefinablePred`,
`Delta0Pred.isPair`, `Delta0Pred.pair_mem`, `Delta0Pred.isFunction`) and
`CohenSymmetry.finite_in`, `IsFiniteIn.finite` for finiteness. Nothing else to reuse.
-/

universe u

namespace E1154.CTM.Iterand

noncomputable section

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel FilterMiller

/-- The first component of a pair in a transitive model lies in the model. -/
theorem carrier_pair_left (M : CTM.{u}) {x y : ZFSet.{u}} (h : ZFSet.pair x y ∈ M.carrier) :
    x ∈ M.carrier :=
  M.model.trans (M.model.trans h (ZFSet.mem_pair.mpr (Or.inl rfl))) (ZFSet.mem_singleton.mpr rfl)

/-- The second component of a pair in a transitive model lies in the model. -/
theorem carrier_pair_right (M : CTM.{u}) {x y : ZFSet.{u}} (h : ZFSet.pair x y ∈ M.carrier) :
    y ∈ M.carrier :=
  M.model.trans (M.model.trans h (ZFSet.mem_pair.mpr (Or.inr rfl))) (ZFSet.mem_pair.mpr (Or.inr rfl))

section Tables

variable (M : CTM.{u}) {β : ZFSet.{u}}
  (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

/-- Closes an equality between two forcing statements whose arguments agree by unfolding. -/
local macro "env_eq" : tactic => `(tactic| (congr 1 <;> first
  | rfl
  | (funext i; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl)))

/-! ### Fixed tables as forcing statements -/

/-- A fixed tree table reads the nodes of height `≤ h` of the tree at `ξ` below `restrict q ξ` iff
a forcing statement holds at `restrict q ξ`, by one formula for all `ξ`. -/
theorem treeTab_forces : ∃ φ : ZFFormula, ∀ {ξ h F tab q : ZFSet.{u}}
    (hξ : ξ ∈ aleph2In M.carrier), q ∈ (csIterPoset M (iterSpec M) hβ).P → ξ ∈ dom q →
    h ∈ M.carrier → F ∈ M.carrier → F ⊆ ξ →
    (ReadsBy M (PreP M hξ) (restrict q ξ) F tab
        (fun G x ↦ ∀ y, HeightLe h y → (y ∈ val G (apply q ξ) ↔ y ∈ x)) ↔
      IsTable M F tab ∧ Forces (csIterPoset M (iterSpec M) hβ) φ (restrict q ξ)
        (tEnv M hβ (csIterPoset M (iterSpec M) hβ) (apply q ξ) (check ∅ tab) (check ∅ F)
          (check ∅ (insert h h)))) := by
  obtain ⟨φ, -, hφ⟩ := (treeBodyD_pure.{u}).exists_formula
  refine ⟨φ, fun {ξ h F tab q} hξ hq hd hh hF hFξ ↦ ?_⟩
  obtain ⟨hc, hσM, hσN, hsub, -⟩ := coord_data M hβ hξ hq hd
  have hξ' := ZFSet.mem_insert_of_mem (aleph2In M.carrier) hξ
  have hPβ : (PreP M hξ).P ⊆ (csIterPoset M (iterSpec M) hβ).P :=
    csIterP_mono (iterSpec M) (csIter_mem_M (iterSpec M) hξ') (csIter_mem_M (iterSpec M) hβ) hsub
  have hcβ := hPβ hc
  have hσR := TopologyByExample.Forcing.TreeIterLocal.name_lift hPβ hσN
  unfold ReadsBy
  constructor
  · rintro ⟨htab, hall⟩
    refine ⟨htab, ?_⟩
    obtain ⟨hρβ, -⟩ := tree_body_iff M hβ hφ hβ (fun _ h ↦ h) hσM hσR.1 hh hF htab
      (Classical.choose_spec (exists_generic M _ hcβ)).1
    refine (forces_iff_forall_generic M _ φ hcβ (fun i ↦ (hρβ i).1)
      fun i ↦ (hρβ i).2).mpr fun G hG hg ↦ ?_
    have hK := csIter_generic_restrict (iterSpec M) hξ' hβ hsub hG
    refine (tree_body_iff M hβ hφ hβ (fun _ h ↦ h) hσM hσR.1 hh hF htab hG).2.mpr ?_
    have hB := hall _ hK ⟨hc, hg⟩
    unfold TreeBody
    simp only [hσR.2 G, onBranch_restrict M hβ hξ hsub hG hFξ] at hB
    exact hB
  · rintro ⟨htab, hforce⟩
    refine ⟨htab, fun H hH hh' ↦ ?_⟩
    obtain ⟨hρξ, hiffξ⟩ := tree_body_iff M hβ hφ hξ' hsub hσM hσN hh hF htab hH
    refine hiffξ.mp ((forall_generic_restrict_iff (iterSpec M) hξ' hβ hsub φ hc
      (fun i ↦ (hρξ i).1) (fun i ↦ (hρξ i).2)).mpr (fun G hG hg ↦ ?_) H hH hh')
    have hK := csIter_generic_restrict (iterSpec M) hξ' hβ hsub hG
    obtain ⟨hρβ, hiffβ⟩ := tree_body_iff M hβ hφ hβ (fun _ h ↦ h) hσM hσR.1 hh hF htab hG
    refine (tree_body_iff M hβ hφ hξ' hsub hσM hσN hh hF htab hK).2.mpr ?_
    have hB := hiffβ.mp ((forces_iff_forall_generic M _ φ hcβ (fun i ↦ (hρβ i).1)
      fun i ↦ (hρβ i).2).mp hforce G hG hg)
    unfold TreeBody at hB ⊢
    simp only [hσR.2 G, onBranch_restrict M hβ hξ hsub hG hFξ]
    exact hB

/-- A fixed bits table reads the bits `k ∈ n` of `τ` below `q` iff a forcing statement holds at
`q`. -/
theorem bitsTab_forces : ∃ φ : ZFFormula, ∀ {τ n F tab q : ZFSet.{u}},
    q ∈ (csIterPoset M (iterSpec M) hβ).P → τ ∈ M.carrier →
    IsName (csIterPoset M (iterSpec M) hβ).P τ → n ∈ M.carrier → F ∈ M.carrier →
    (ReadsBy M (csIterPoset M (iterSpec M) hβ) q F tab
        (fun G w ↦ ∀ k ∈ n, ZFSet.pair k (apply w k) ∈ val G τ) ↔
      IsTable M F tab ∧ Forces (csIterPoset M (iterSpec M) hβ) φ q
        (bEnv M hβ τ (check ∅ tab) (check ∅ F) (check ∅ n))) := by
  obtain ⟨φ, -, hφ⟩ := (bitsBodyD_pure.{u}).exists_formula
  refine ⟨φ, fun {τ n F tab q} hq hτM hτN hn hF ↦ ?_⟩
  unfold ReadsBy
  constructor
  · rintro ⟨htab, hall⟩
    obtain ⟨hρ, -⟩ := bits_body_iff M hβ hφ hτM hτN hn hF htab
      (Classical.choose_spec (exists_generic M _ hq)).1
    refine ⟨htab, (forces_iff_forall_generic M _ φ hq (fun i ↦ (hρ i).1)
      fun i ↦ (hρ i).2).mpr fun G hG hg ↦ ?_⟩
    exact ((bits_body_iff M hβ hφ hτM hτN hn hF htab hG).2).mpr (hall G hG hg)
  · rintro ⟨htab, hforce⟩
    refine ⟨htab, fun G hG hg ↦ ?_⟩
    obtain ⟨hρ, hiff⟩ := bits_body_iff M hβ hφ hτM hτN hn hF htab hG
    exact hiff.mp ((forces_iff_forall_generic M _ φ hq (fun i ↦ (hρ i).1)
      fun i ↦ (hρ i).2).mp hforce G hG hg)

/-! ### Definability of the table predicates -/

private def ttMap : ℕ → ℕ
  | 0 => 9
  | 1 => 0
  | 2 => 8
  | 3 => 7
  | 4 => 6
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | _ => 4

/-- **`TreeTab` is definable**, in `ξ, h, F, q, tab` at `0, …, 4`, for conditions `q` with
`ξ ∈ dom q`. -/
theorem definable_treeTab : DefinablePred M.carrier (fun ρ ↦
    ρ 3 ∈ (csIterPoset M (iterSpec M) hβ).P ∧ ρ 0 ∈ dom (ρ 3) ∧
      TreeTab M (ρ 3) (ρ 0) (ρ 1) (ρ 2) (ρ 4)) := by
  obtain ⟨φ, hφ⟩ := treeTab_forces M hβ
  let P := csIterPoset M (iterSpec M) hβ
  have ht := M.model.trans
  have hn := TransitiveModel.nonempty (M := M.carrier)
  have h0 := TransitiveModel.empty_mem M.carrier
  have hck : DefinablePred M.carrier (fun ρ ↦ ρ 1 = check ∅ (ρ 0)) := definable2_check h0
  have hc1 := gDot_mem P
  have hc2 := check_mem h0 (throughSet_mem M hβ)
  have hc3 := check_mem h0 (iPar_mem 4 : (st pNorm.Full : ZFSet.{u}) ∈ M.carrier)
  have hc4 := check_mem h0 (iPar_mem 7 : (graph LongGe : ZFSet.{u}) ∈ M.carrier)
  -- after `c, σ, ct, cF, s, cs`: `cs, s, cF, ct, σ, c, ξ, h, F, q, tab` at `0, …, 10`
  have hF := ((((definable_forces_map P φ ttMap).spec hc1).spec hc2).spec hc3).spec hc4
  have e6 := DefinablePred.ex ((hck.reindex fun | 0 => 1 | _ => 0).and hF)
  have e5 := DefinablePred.ex ((Delta0Pred.isSucc ht hn 6 0).toDefinable.and e6)
  have e4 := DefinablePred.ex ((hck.reindex fun | 0 => 6 | _ => 0).and e5)
  have e3 := DefinablePred.ex ((hck.reindex fun | 0 => 7 | _ => 0).and e4)
  have e2 := DefinablePred.ex ((Delta0Pred.pair_mem ht hn 2 0 5).toDefinable.and e3)
  have e1 := DefinablePred.ex ((Delta0Pred.isRestrict ht hn 4 1 0).toDefinable.and e2)
  have hfin : DefinablePred M.carrier (fun ρ ↦ IsFiniteIn M.carrier (ρ 2)) :=
    (show DefinablePred M.carrier (fun ρ ↦ IsFiniteIn M.carrier (ρ 0)) from
      definable1_isFiniteIn).reindex fun _ ↦ 2
  have h := (DefinablePred.mem_const P.P_mem 3).and
    ((Delta0Pred.mem_dom ht hn 0 3).toDefinable.and
    ((DefinablePred.ball ht 2 (Delta0Pred.mem_dom ht hn 0 4).toDefinable).and (hfin.and
    ((Delta0Pred.subset ht hn 2 0).toDefinable.and
    (((definable_isTable M).reindex fun | 0 => 2 | _ => 4).and e1)))))
  refine h.of_iff fun ρ hρ ↦ and_congr_right fun hq ↦ and_congr_right fun hd ↦ ?_
  have hfun := ((mem_csIterP (iterSpec M) hβ).mp hq).2.1
  have hξ := coord_lt M hβ hq hd
  have hsM := TransitiveModel.insert_mem (hρ 1) (hρ 1)
  unfold TreeTab
  constructor
  · rintro ⟨hFq, hFfin, hFξ, htab, c, -, hc, σ, -, hσ, ct, -, hct, cF, -, hcF, s, -, hs, cs, -,
      hcs, hf⟩
    have hc' : c = restrict (ρ 3) (ρ 0) := hc
    have hσ' : apply (ρ 3) (ρ 0) = σ := apply_eq_of_mem hfun hσ
    have hct' : ct = check ∅ (ρ 4) := hct
    have hcF' : cF = check ∅ (ρ 2) := hcF
    have hs' : s = insert (ρ 1) (ρ 1) := hs
    have hcs' : cs = check ∅ s := hcs
    subst hc' hσ' hct' hcF' hs' hcs'
    refine ⟨fun x hx ↦ hFq x hx, hFfin.finite, hξ, hFξ,
      (hφ hξ hq hd (hρ 1) (hρ 2) hFξ).mpr ⟨htab, ?_⟩⟩
    exact cast (by env_eq) hf
  · rintro ⟨hFq, hFfin, hξ', hFξ, hR⟩
    obtain ⟨htab, hf⟩ := (hφ hξ' hq hd (hρ 1) (hρ 2) hFξ).mp hR
    refine ⟨fun x hx ↦ hFq hx, CohenSymmetry.finite_in (hρ 2) hFfin, hFξ, htab, _,
      restrict_mem (hρ 3) (hρ 0), rfl, _, apply_mem (hρ 3) (hρ 0), pair_apply_mem hfun hd, _,
      check_mem h0 (hρ 4), rfl, _, check_mem h0 (hρ 2), rfl, _, hsM, rfl, _, check_mem h0 hsM,
      rfl, ?_⟩
    exact cast (by env_eq) hf

private def btMap : ℕ → ℕ
  | 0 => 9
  | 1 => 0
  | 2 => 6
  | 3 => 5
  | 4 => 4
  | 5 => 2
  | _ => 1

/-- **`BitsTab` is definable**, in `τ, j, F, q, tab` at `0, …, 4`, for conditions `q` and names
`τ`. -/
theorem definable_bitsTab : DefinablePred M.carrier (fun ρ ↦
    ρ 3 ∈ (csIterPoset M (iterSpec M) hβ).P ∧ IsName (csIterPoset M (iterSpec M) hβ).P (ρ 0) ∧
      BitsTab M hβ (ρ 0) (ρ 3) (ρ 1) (ρ 2) (ρ 4)) := by
  obtain ⟨φ, hφ⟩ := bitsTab_forces M hβ
  let P := csIterPoset M (iterSpec M) hβ
  have ht := M.model.trans
  have hn := TransitiveModel.nonempty (M := M.carrier)
  have h0 := TransitiveModel.empty_mem M.carrier
  have hgd := gDot_mem P
  have hcT := check_mem h0 (throughSet_mem M hβ)
  have hck : DefinablePred M.carrier (fun ρ ↦ ρ 1 = check ∅ (ρ 0)) := definable2_check h0
  -- after `ct, cF, s, cn`: `cn, s, cF, ct, τ, j, F, q, tab` at `0, …, 8`
  have hF := ((definable_forces_map P φ btMap).spec hgd).spec hcT
  have e4 := DefinablePred.ex ((hck.reindex fun | 0 => 1 | _ => 0).and hF)
  have e3 := DefinablePred.ex ((Delta0Pred.isSucc ht hn 4 0).toDefinable.and e4)
  have e2 := DefinablePred.ex ((hck.reindex fun | 0 => 4 | _ => 0).and e3)
  have e1 := DefinablePred.ex ((hck.reindex fun | 0 => 5 | _ => 0).and e2)
  have hfin : DefinablePred M.carrier (fun ρ ↦ IsFiniteIn M.carrier (ρ 2)) :=
    (show DefinablePred M.carrier (fun ρ ↦ IsFiniteIn M.carrier (ρ 0)) from
      definable1_isFiniteIn).reindex fun _ ↦ 2
  have h := (DefinablePred.mem_const P.P_mem 3).and ((show DefinablePred M.carrier
    (fun ρ ↦ IsName P.P (ρ 0)) from definable1_isName P.P_mem).and
    ((DefinablePred.ball ht 2 (Delta0Pred.mem_dom ht hn 0 4).toDefinable).and (hfin.and
    (((definable_isTable M).reindex fun | 0 => 2 | _ => 4).and e1))))
  refine h.of_iff fun ρ hρ ↦ and_congr_right fun hq ↦ and_congr_right fun hτ ↦ ?_
  have hsM := TransitiveModel.insert_mem (hρ 1) (hρ 1)
  unfold BitsTab
  constructor
  · rintro ⟨hFq, hFfin, htab, ct, -, hct, cF, -, hcF, s, -, hs, cn, -, hcn, hf⟩
    have hct' : ct = check ∅ (ρ 4) := hct
    have hcF' : cF = check ∅ (ρ 2) := hcF
    have hs' : s = insert (ρ 1) (ρ 1) := hs
    have hcn' : cn = check ∅ s := hcn
    subst hct' hcF' hs' hcn'
    refine ⟨fun x hx ↦ hFq x hx, hFfin.finite,
      (hφ hq (hρ 0) hτ hsM (hρ 2)).mpr ⟨htab, ?_⟩⟩
    exact cast (by env_eq) hf
  · rintro ⟨hFq, hFfin, hR⟩
    obtain ⟨htab, hf⟩ := (hφ hq (hρ 0) hτ hsM (hρ 2)).mp hR
    refine ⟨fun x hx ↦ hFq hx, CohenSymmetry.finite_in (hρ 2) hFfin, htab, _,
      check_mem h0 (hρ 4), rfl, _, check_mem h0 (hρ 2), rfl, _, hsM, rfl, _, check_mem h0 hsM,
      rfl, ?_⟩
    exact cast (by env_eq) hf

/-! ### `ValidW` with graphs instead of values -/

/-- `ValidW` with the values of `TT`, `BT`, `LT` as pairs of their graphs (arguments in the
order `θ, τ, LT, BT, TT, q` of the definability proof). -/
def ValidB (θ τ LT BT TT q : ZFSet.{u}) : Prop :=
  q ∈ (csIterPoset M (iterSpec M) hβ).P ∧ θ ∈ dom q ∧
    IsFunction TT ∧ IsFunction BT ∧ IsFunction LT ∧
    (∀ ξ ∈ M.carrier, ξ ∈ dom q → θ ⊆ ξ → ∀ h ∈ ZFSet.omega.{u},
      ∃ F ∈ M.carrier, ∃ tab ∈ M.carrier,
        (∃ a ∈ M.carrier, a = ZFSet.pair ξ h ∧ ∃ b ∈ M.carrier, b = ZFSet.pair F tab ∧
          ZFSet.pair a b ∈ TT) ∧
        (q ∈ (csIterPoset M (iterSpec M) hβ).P ∧ ξ ∈ dom q ∧ TreeTab M q ξ h F tab)) ∧
    (∀ j ∈ ZFSet.omega.{u}, ∃ F ∈ M.carrier, ∃ tab ∈ M.carrier,
      (∃ b ∈ M.carrier, b = ZFSet.pair F tab ∧ ZFSet.pair j b ∈ BT) ∧
      (q ∈ (csIterPoset M (iterSpec M) hβ).P ∧ IsName (csIterPoset M (iterSpec M) hβ).P τ ∧
        BitsTab M hβ τ q j F tab)) ∧
    (∀ ξ ∈ M.carrier, ξ ∈ dom q → θ ⊆ ξ → ∃ L ∈ ZFSet.omega.{u}, ZFSet.pair ξ L ∈ LT ∧
      (q ∈ (csIterPoset M (iterSpec M) hβ).P ∧
        ∃ hξ : ξ ∈ aleph2In M.carrier, Activated M hξ L q)) ∧
    (∀ ξ ∈ M.carrier, ξ ∈ dom q → θ ⊆ ξ → ∀ ξ' ∈ M.carrier, ξ' ∈ dom q → θ ⊆ ξ' →
      ∀ L ∈ M.carrier, ZFSet.pair ξ L ∈ LT → ZFSet.pair ξ' L ∈ LT → ξ = ξ')

theorem validW_iff {τ θ q TT BT LT : ZFSet.{u}}
    (hτ : IsName (csIterPoset M (iterSpec M) hβ).P τ) (hqM : q ∈ M.carrier)
    (hTT : TT ∈ M.carrier) (hBT : BT ∈ M.carrier) (hLT : LT ∈ M.carrier) :
    ValidW M hβ τ θ q TT BT LT ↔ ValidB M hβ θ τ LT BT TT q := by
  have ht := M.model.trans
  have hω : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have hdq : dom q ∈ M.carrier := dom_mem hqM
  constructor
  · rintro ⟨hq, hθ, -, -, -, fTT, fBT, fLT, cTT, cBT, cLT, cinj⟩
    refine ⟨hq, hθ, fTT, fBT, fLT, ?_, ?_, ?_, ?_⟩
    · intro ξ hξM hd hθξ h hh
      obtain ⟨hdom, F, tab, he, htt⟩ := cTT ξ ⟨hd, hθξ⟩ h hh
      have hmem : ZFSet.pair (ZFSet.pair ξ h) (ZFSet.pair F tab) ∈ TT :=
        he ▸ pair_apply_mem fTT hdom
      have hpM := carrier_pair_right M (ht hTT hmem)
      exact ⟨F, carrier_pair_left M hpM, tab, carrier_pair_right M hpM,
        ⟨_, TransitiveModel.pair_mem hξM (ht hω hh), rfl, _, hpM, rfl, hmem⟩, hq, hd, htt⟩
    · intro j hj
      obtain ⟨hdom, F, tab, he, hbt⟩ := cBT j hj
      have hmem : ZFSet.pair j (ZFSet.pair F tab) ∈ BT := he ▸ pair_apply_mem fBT hdom
      have hpM := carrier_pair_right M (ht hBT hmem)
      exact ⟨F, carrier_pair_left M hpM, tab, carrier_pair_right M hpM,
        ⟨_, hpM, rfl, hmem⟩, hq, hτ, hbt⟩
    · intro ξ _ hd hθξ
      obtain ⟨hdom, hLω, hξ, hact⟩ := cLT ξ ⟨hd, hθξ⟩
      exact ⟨_, hLω, pair_apply_mem fLT hdom, hq, hξ, hact⟩
    · intro ξ _ hd hθξ ξ' _ hd' hθξ' L _ h1 h2
      exact cinj ξ ξ' ⟨hd, hθξ⟩ ⟨hd', hθξ'⟩
        (by rw [apply_eq_of_mem fLT h1, apply_eq_of_mem fLT h2])
  · rintro ⟨hq, hθ, fTT, fBT, fLT, bTT, bBT, bLT, binj⟩
    refine ⟨hq, hθ, hTT, hBT, hLT, fTT, fBT, fLT, ?_, ?_, ?_, ?_⟩
    · rintro ξ ⟨hd, hθξ⟩ h hh
      obtain ⟨F, -, tab, -, ⟨a, -, rfl, b, -, rfl, hmem⟩, -, -, htt⟩ :=
        bTT ξ (ht hdq hd) hd hθξ h hh
      exact ⟨mem_dom.mpr ⟨_, hmem⟩, F, tab, apply_eq_of_mem fTT hmem, htt⟩
    · intro j hj
      obtain ⟨F, -, tab, -, ⟨b, -, rfl, hmem⟩, -, -, hbt⟩ := bBT j hj
      exact ⟨mem_dom.mpr ⟨_, hmem⟩, F, tab, apply_eq_of_mem fBT hmem, hbt⟩
    · rintro ξ ⟨hd, hθξ⟩
      obtain ⟨L, hL, hmem, -, hξ, hact⟩ := bLT ξ (ht hdq hd) hd hθξ
      have he : apply LT ξ = L := apply_eq_of_mem fLT hmem
      exact ⟨mem_dom.mpr ⟨_, hmem⟩, he ▸ hL, hξ, he ▸ hact⟩
    · rintro ξ ξ' ⟨hd, hθξ⟩ ⟨hd', hθξ'⟩ he
      obtain ⟨L, hL, hmem, -⟩ := bLT ξ (ht hdq hd) hd hθξ
      obtain ⟨L', -, hmem', -⟩ := bLT ξ' (ht hdq hd') hd' hθξ'
      have hLL : L = L' := by
        rw [← apply_eq_of_mem fLT hmem, ← apply_eq_of_mem fLT hmem', he]
      subst hLL
      exact binj ξ (ht hdq hd) hd hθξ ξ' (ht hdq hd') hd' hθξ' L (ht hω hL) hmem hmem'

/-- `ValidB` is definable, in `θ, τ, LT, BT, TT, q` at `0, …, 5`. -/
theorem definable_validB : DefinablePred M.carrier (fun ρ ↦
    ValidB M hβ (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) := by
  let P := csIterPoset M (iterSpec M) hβ
  have ht := M.model.trans
  have hn := TransitiveModel.nonempty (M := M.carrier)
  have hω : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have dTree := definable_treeTab M hβ
  have dBits := definable_bitsTab M hβ
  have dAct := definable_activated M hβ
  -- inside `ξ, h, F, tab, a, b`: `b, a, tab, F, h, ξ, θ, τ, LT, BT, TT, q` at `0, …, 11`
  have cT : DefinablePred M.carrier (fun ρ ↦ ∀ ξ ∈ M.carrier, ξ ∈ dom (ρ 5) → ρ 0 ⊆ ξ →
      ∀ h ∈ ZFSet.omega.{u}, ∃ F ∈ M.carrier, ∃ tab ∈ M.carrier,
        (∃ a ∈ M.carrier, a = ZFSet.pair ξ h ∧ ∃ b ∈ M.carrier, b = ZFSet.pair F tab ∧
          ZFSet.pair a b ∈ ρ 4) ∧
        (ρ 5 ∈ P.P ∧ ξ ∈ dom (ρ 5) ∧ TreeTab M (ρ 5) ξ h F tab)) :=
    (DefinablePred.all ((Delta0Pred.mem_dom ht hn 0 6).toDefinable.imp
      ((Delta0Pred.subset ht hn 1 0).toDefinable.imp
      (DefinablePred.ball_const ht hω (DefinablePred.ex (DefinablePred.ex
        ((DefinablePred.ex ((Delta0Pred.isPair ht hn 4 3 0).toDefinable.and
          (DefinablePred.ex ((Delta0Pred.isPair ht hn 3 2 0).toDefinable.and
            (Delta0Pred.pair_mem ht hn 1 0 10).toDefinable)))).and
        (dTree.reindex fun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 9 | _ => 0)))))))).of_iff
      fun _ _ ↦ Iff.rfl
  -- inside `j, F, tab, b`: `b, tab, F, j, θ, τ, LT, BT, TT, q` at `0, …, 9`
  have cB : DefinablePred M.carrier (fun ρ ↦ ∀ j ∈ ZFSet.omega.{u}, ∃ F ∈ M.carrier,
      ∃ tab ∈ M.carrier, (∃ b ∈ M.carrier, b = ZFSet.pair F tab ∧ ZFSet.pair j b ∈ ρ 3) ∧
        (ρ 5 ∈ P.P ∧ IsName P.P (ρ 1) ∧ BitsTab M hβ (ρ 1) (ρ 5) j F tab)) :=
    (DefinablePred.ball_const ht hω (DefinablePred.ex (DefinablePred.ex
      ((DefinablePred.ex ((Delta0Pred.isPair ht hn 2 1 0).toDefinable.and
          (Delta0Pred.pair_mem ht hn 3 0 7).toDefinable)).and
        (dBits.reindex fun | 0 => 4 | 1 => 2 | 2 => 1 | 3 => 8 | _ => 0))))).of_iff
      fun _ _ ↦ Iff.rfl
  -- inside `ξ, L`: `L, ξ, θ, τ, LT, BT, TT, q` at `0, …, 7`
  have cL : DefinablePred M.carrier (fun ρ ↦ ∀ ξ ∈ M.carrier, ξ ∈ dom (ρ 5) → ρ 0 ⊆ ξ →
      ∃ L ∈ ZFSet.omega.{u}, ZFSet.pair ξ L ∈ ρ 2 ∧
        (ρ 5 ∈ P.P ∧ ∃ hξ : ξ ∈ aleph2In M.carrier, Activated M hξ L (ρ 5))) :=
    (DefinablePred.all ((Delta0Pred.mem_dom ht hn 0 6).toDefinable.imp
      ((Delta0Pred.subset ht hn 1 0).toDefinable.imp
      (DefinablePred.bex_const ht hω ((Delta0Pred.pair_mem ht hn 1 0 4).toDefinable.and
        (dAct.reindex fun | 0 => 1 | 1 => 0 | _ => 7)))))).of_iff fun _ _ ↦ Iff.rfl
  -- inside `ξ, ξ', L`: `L, ξ', ξ, θ, τ, LT, BT, TT, q` at `0, …, 8`
  have cI : DefinablePred M.carrier (fun ρ ↦ ∀ ξ ∈ M.carrier, ξ ∈ dom (ρ 5) → ρ 0 ⊆ ξ →
      ∀ ξ' ∈ M.carrier, ξ' ∈ dom (ρ 5) → ρ 0 ⊆ ξ' →
        ∀ L ∈ M.carrier, ZFSet.pair ξ L ∈ ρ 2 → ZFSet.pair ξ' L ∈ ρ 2 → ξ = ξ') :=
    (DefinablePred.all ((Delta0Pred.mem_dom ht hn 0 6).toDefinable.imp
      ((Delta0Pred.subset ht hn 1 0).toDefinable.imp
      (DefinablePred.all ((Delta0Pred.mem_dom ht hn 0 7).toDefinable.imp
        ((Delta0Pred.subset ht hn 2 0).toDefinable.imp
        (DefinablePred.all ((Delta0Pred.pair_mem ht hn 2 0 5).toDefinable.imp
          ((Delta0Pred.pair_mem ht hn 1 0 5).toDefinable.imp
            (DefinablePred.eq hn 2 1)))))))))).of_iff fun _ _ ↦ Iff.rfl
  have h := (DefinablePred.mem_const P.P_mem 5).and
    ((Delta0Pred.mem_dom ht hn 0 5).toDefinable.and
    ((Delta0Pred.isFunction ht hn 4).toDefinable.and
    ((Delta0Pred.isFunction ht hn 3).toDefinable.and
    ((Delta0Pred.isFunction ht hn 2).toDefinable.and (cT.and (cB.and (cL.and cI)))))))
  exact h.of_iff fun _ _ ↦ Iff.rfl

/-- **The conditions with ground tables form a definable set** (for a name `τ`). -/
theorem definable_validW {θ τ : ZFSet.{u}} (hθM : θ ∈ M.carrier) (hτM : τ ∈ M.carrier)
    (hτ : IsName (csIterPoset M (iterSpec M) hβ).P τ) :
    Definable1 M.carrier (fun q ↦ ∃ TT ∈ M.carrier, ∃ BT ∈ M.carrier, ∃ LT ∈ M.carrier,
      ValidW M hβ τ θ q TT BT LT) := by
  have h := DefinablePred.ex (DefinablePred.ex (DefinablePred.ex
    (((definable_validB M hβ).spec hθM).spec hτM)))
  refine h.of_iff fun ρ hρ ↦ exists_congr fun TT ↦ and_congr_right fun hTT ↦
    exists_congr fun BT ↦ and_congr_right fun hBT ↦ exists_congr fun LT ↦
      and_congr_right fun hLT ↦ (validW_iff M hβ hτ (hρ 0) hTT hBT hLT).symm

end Tables

end

end E1154.CTM.Iterand
