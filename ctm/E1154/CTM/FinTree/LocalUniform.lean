/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): ported from
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/LocalUniform.lean` to the class
`FinTreeIteration` (see `E1154/CTM/FinTree/Basic.lean`), in the namespace
`TopologyByExample.Forcing.FinTree`; the mathematics is unchanged.
-/
module

public import E1154.CTM.FinTree.LocalBasic

/-!
# A uniform test for protection in the countable support tree iteration

To let the coordinate vary, work in the fixed ambient poset. A comparison which
fails in an initial extension also fails in some full extension. Indeed, force its
negation below a stronger initial segment and use the restricted full generic.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree.TreeIterLocal

open TopologyByExample.Forcing.TreeIterFusion

variable [FinTreeIteration.{u}]

omit [FinTreeIteration.{u}] in
/-- A name for a smaller poset is also a name for a larger one. Its value in a
filter only depends on the trace of the filter on the smaller poset. -/
theorem name_lift {P R σ : ZFSet.{u}} (hs : P ⊆ R) (hσ : IsName P σ) :
    IsName R σ ∧ ∀ G : Set ZFSet.{u}, val {p | p ∈ P ∧ p ∈ G} σ = val G σ := by
  induction hr : σ.rank using WellFoundedLT.induction generalizing σ with
  | ind α ih =>
    have h {τ p} (hx : ZFSet.pair τ p ∈ σ) :=
      ih τ.rank (hr ▸ rank_lt_of_pair_mem_left hx) (hσ.of_pair_mem hx).1 rfl
    constructor
    · refine isName_iff.mpr fun z hz ↦ ?_
      obtain ⟨τ, p, rfl, hp, -⟩ := isName_iff.mp hσ _ hz
      exact ⟨τ, p, rfl, hs hp, (h hz).1⟩
    intro G
    ext z
    rw [mem_val, mem_val]
    constructor
    · rintro ⟨τ, p, hx, hp, rfl⟩
      exact ⟨τ, p, hx, hp.2, ((h hx).2 G).symm⟩
    rintro ⟨τ, p, hx, hp, rfl⟩
    exact ⟨τ, p, hx, ⟨(hσ.of_pair_mem hx).2, hp⟩, (h hx).2 G⟩

variable {M : CTM.{u}} {β ξ n p q : ZFSet.{u}}
  {hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)}
  {hξ : ξ ∈ aleph2In M.carrier}

/-- The same parameters are available as names both at ξ and at the ambient stage. -/
def params (n σ τ : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => σ
  | 1 => τ
  | 2 => check ∅ ZFSet.omega
  | 3 => check ∅ (finSeqs ZFSet.omega)
  | 4 => check ∅ n
  | 5 => check ∅ (FinTreeIteration.aux 0)
  | 6 => check ∅ (FinTreeIteration.aux 1)
  | 7 => check ∅ (FinTreeIteration.aux 2)
  | _ => check ∅ (FinTreeIteration.aux 3)

private theorem params_mem {σ τ : ZFSet.{u}} (hn : n ∈ M.carrier)
    (hσ : σ ∈ (stage M hξ).B) (hτ : τ ∈ (stage M hξ).B) (i : ℕ) :
    params n σ τ i ∈ M.carrier ∧ IsName (prev M hξ).P (params n σ τ i) := by
  let P := prev M hξ
  let Q := stage M hξ
  have hw : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have h {x} (hx : x ∈ M.carrier) :=
    And.intro (check_mem P.one_mem hx) (isName_check P.one_mem_P x)
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _
  · exact ⟨M.model.trans Q.B_mem hσ, Q.B_names _ hσ⟩
  · exact ⟨M.model.trans Q.B_mem hτ, Q.B_names _ hτ⟩
  · exact h hw
  · exact h (finSeqs_mem_of_mem hw)
  · exact h hn
  · exact h (FinTreeIteration.aux_mem M.carrier 0)
  · exact h (FinTreeIteration.aux_mem M.carrier 1)
  · exact h (FinTreeIteration.aux_mem M.carrier 2)
  exact h (FinTreeIteration.aux_mem M.carrier 3)

private theorem eval_tree (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    {G : Set ZFSet.{u}} (hG : IsGeneric (prev M hξ) G)
    (hp : p ∈ (csIterPoset M (FinTreeIteration.spec M) hβ).P)
    (hd : ξ ∈ dom p) (hg : restrict p ξ ∈ G) :
    val G (apply p ξ) ∈ (FinTreeIteration.poset (M.extend _ hG).carrier).P := by
  let Q := stage M hξ
  have ha := (mem_csIterP (FinTreeIteration.spec M) hβ).mp hp
  obtain ⟨hb, hf⟩ := ha.2.2.2.2 ξ (ha.2.2.1 hd) hd
  rw [← FinTreeIteration.eval M hξ hG, Q.eval_P hG]
  exact (truth_mem hG (M.model.trans Q.B_mem hb) Q.Q_P_mem
    (Q.B_names _ hb) Q.Q_P_name).mpr ⟨_, hg, hf⟩

theorem uniform_formula (M : CTM.{u}) {β : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) :
    ∃ φ : ZFFormula, ∀ ξ (hξ : ξ ∈ aleph2In M.carrier) n, n ∈ M.carrier →
      ∀ q p, (csIterPoset M (FinTreeIteration.spec M) hβ).Le q p → ξ ∈ dom p →
        (Forces (csIterPoset M (FinTreeIteration.spec M) hβ) φ (restrict q ξ)
          (params n (apply q ξ) (apply p ξ)) ↔ TreeIterKeep M hξ n q p) := by
  have hraw := FinTreeIteration.pure.{u}
  obtain ⟨φ, _, hφ⟩ := hraw.exists_formula
  refine ⟨φ, fun ξ hξ n hn q p hle hd ↦ ?_⟩
  let S := FinTreeIteration.spec M
  let P := prev M hξ
  let R := csIterPoset M S hβ
  have hx := ZFSet.mem_insert_of_mem (aleph2In M.carrier) hξ
  have hq := (mem_csIterP S hβ).mp hle.mem_left
  have hp := (mem_csIterP S hβ).mp hle.mem_right
  have hdq := ((csIterPoset_le_iff S hβ).mp hle).2.2.1 hd
  have hξβ := hp.2.2.1 hd
  have hsub := (csIter_isOrdinal S hβ).isTransitive ξ hξβ
  have hPR : P.P ⊆ R.P := csIterP_mono S (csIter_mem_M S hx) (csIter_mem_M S hβ) hsub
  have hres := csIter_le_restrict S hx hβ hle
  let ρ := params n (apply q ξ) (apply p ξ)
  have hρ : ∀ i, ρ i ∈ M.carrier ∧ IsName P.P (ρ i) :=
    params_mem (hξ := hξ) hn (hq.2.2.2.2 ξ hξβ hdq).1 (hp.2.2.2.2 ξ hξβ hd).1
  have hρR i := name_lift hPR (hρ i).2
  have hi (G) (hG : IsGeneric P G) (hg : restrict q ξ ∈ G) :
      Realize (M.extend P hG).carrier φ (val G ∘ ρ) ↔
        FinTreeIteration.leAt (M.extend P hG).carrier n (val G (apply q ξ)) (val G (apply p ξ)) := by
    rw [hφ _ (M.extend P hG).model.trans (val G ∘ ρ) fun i ↦
      ⟨ρ i, (hρ i).1, (hρ i).2, rfl⟩]
    have h0 : (∅ : ZFSet.{u}) ∈ G := hG.one_mem
    have he : val G ∘ ρ =
        treeParams FinTreeIteration.aux n (val G (apply q ξ)) (val G (apply p ξ)) := by
      funext i
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp [ρ, params, treeParams, val_check h0]
    rw [he]
    exact FinTreeIteration.test_iff (eval_tree hβ hG hle.mem_left hdq hg)
      (eval_tree hβ hG hle.mem_right hd (hG.upward hg hres.mem_right hres))
  have href (G) (hG : IsGeneric R G) :
      Realize (M.extend R hG).carrier φ (val G ∘ ρ) ↔
        Realize (M.extend P (csIter_generic_restrict S hx hβ hsub hG)).carrier φ
          (val {p | p ∈ P.P ∧ p ∈ G} ∘ ρ) := by
    have hH := csIter_generic_restrict S hx hβ hsub hG
    rw [hφ _ (M.extend R hG).model.trans (val G ∘ ρ) fun i ↦
      ⟨ρ i, (hρ i).1, (hρR i).1, rfl⟩,
      hφ _ (M.extend P hH).model.trans (val {p | p ∈ P.P ∧ p ∈ G} ∘ ρ) fun i ↦
        ⟨ρ i, (hρ i).1, (hρ i).2, rfl⟩]
    have he : val {p | p ∈ P.P ∧ p ∈ G} ∘ ρ = val G ∘ ρ :=
      funext fun i ↦ (hρR i).2 G
    rw [he]
  rw [forces_iff_forall_generic M R φ (hPR hres.mem_left)
    (fun i ↦ (hρ i).1) (fun i ↦ (hρR i).1)]
  constructor
  · intro hall H hH hh
    apply (hi H hH hh).mp
    by_contra hf
    obtain ⟨a, ha, haf⟩ := (truth_lemma hH (.not φ) (fun i ↦ (hρ i).1)
      (fun i ↦ (hρ i).2)).mp ((realize_not _ _ _).mpr hf)
    obtain ⟨r, hr, hra, hrq⟩ := hH.directed ha hh
    obtain ⟨G, hG, hg⟩ := exists_generic M R (hPR (hH.subset hr))
    have hK := csIter_generic_restrict S hx hβ hsub hG
    have hk : r ∈ {p | p ∈ P.P ∧ p ∈ G} := ⟨hH.subset hr, hg⟩
    have hneg := (truth_lemma hK (.not φ) (fun i ↦ (hρ i).1) (fun i ↦ (hρ i).2)).mpr
      ⟨r, hk, haf.mono hra⟩
    exact (realize_not _ _ _).mp hneg ((href G hG).mp (hall G hG
      (hK.upward hk hres.mem_left hrq).2))
  intro hk G hG hg
  have hK := csIter_generic_restrict S hx hβ hsub hG
  exact (href G hG).mpr ((hi _ hK ⟨hres.mem_left, hg⟩).mpr
    (hk _ hK ⟨hres.mem_left, hg⟩))

end TopologyByExample.Forcing.FinTree.TreeIterLocal
