import E1154.CTM.IterandSpec
import E1154.CTM.Reals
import E1154.Codes

/-!
# The generic slalom of an iterand (WP2, for WP3's `StagesIn.slalom`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §§3-4): the iterand at coordinate `θ` adds the
slalom `S^θ`, whose option `S^θ_k` at level `k` is the one chosen by the generic branch. Over a
countable transitive model `N` and a filter `H` generic for the tree forcing `iterPoset N`:

* `genNodes N H` are the nodes lying in every condition of `H` (the real `genBranch` of
  `IterandSpec`); it has exactly one node of each length (`genNodes_level`, by density of
  cones);
* `genSlalom N H k` is the option coded by the last entry of the node of length `k + 1`;
* `genSlalom_isSlalom`: it is a slalom in the sense of core `IsSlalom` (`|S_k| ≤ 2^{B_k}`);
* `genSlalom_slalomIn`: it belongs to the extension (`SlalomIn` of `E1154.CTM.Reals`).

## Search record (25 Dec 2026)

Reused: `genBranch`, `mem_rd_genBranch` (`IterandSpec`), `sterm_cone`, `real_cone`
(`IterandProper`), `Term.nodeLen`, `Term.nodeGet` (`IterandPoset`), core `IsSlalom`, WP1's
`SlalomIn`, topology-by-example's `FilterMiller` calculus (`rdef`, `STerm.real`, `real_rd`).
No generic slalom of a tree forcing exists in topology-by-example@bc1c08a or Mathlib.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TransitiveModel FilterMiller ProperIteration

variable {N : CTM.{u}} {H : Set ZFSet.{u}}

/-- The nodes in every condition of the generic filter. -/
noncomputable abbrev genNodes (N : CTM.{u}) (H : Set ZFSet.{u}) : Set (List ℕ) :=
  rd (List ℕ) (genBranch (iterPoset N.carrier) H)

/-- The generic branch has exactly one node of each length. -/
theorem genNodes_level (hH : IsGeneric (iterPoset N.carrier) H) (k : ℕ) :
    ∃ s ∈ genNodes N H, s.length = k ∧ ∀ t ∈ genNodes N H, t.length = k → t = s := by
  have hHP : H ⊆ (iterPoset N.carrier).P := hH.subset
  have hX := mem_rd_genBranch hHP
  have hDdef : DefinablePred N.carrier (fun ρ ↦ ∃ w : List ℕ, w.length = k ∧
      rd (List ℕ) (ρ 0) ⊆ CappedNorm.cone (rd (List ℕ) (ρ 0)) w) := by
    rdef [Term.nodeLen, sterm_cone]
  have hD : ZFSet.sep (fun y ↦ ∃ w : List ℕ, w.length = k ∧
      rd (List ℕ) y ⊆ CappedNorm.cone (rd (List ℕ) y) w) (iterP N.carrier) ∈ N.carrier :=
    sep_mem_of_definable (hDdef.of_iff fun _ _ ↦ Iff.rfl) iterP_mem
  have hdense : (iterPoset N.carrier).IsDense (ZFSet.sep (fun y ↦ ∃ w : List ℕ,
      w.length = k ∧ rd (List ℕ) y ⊆ CappedNorm.cone (rd (List ℕ) y) w) (iterP N.carrier)) := by
    intro p hp
    obtain ⟨T, hT, hTc, rfl⟩ := mem_iterP.mp hp
    obtain ⟨t, ht, hl⟩ := hTc.tree.exists_level k
    refine ⟨_, ZFSet.mem_sep.mpr ⟨mem_iterP.mpr ⟨_, real_cone hT t, hTc.cone ht, rfl⟩, t, hl,
      ?_⟩, iterPoset_le_st.mpr ⟨real_cone hT t, hT, hTc.cone ht, hTc, CappedNorm.cone_subset⟩⟩
    rw [rd_st]
    exact fun s hs ↦ ⟨hs, hs.2⟩
  obtain ⟨q, hqH, hqD⟩ := hH.meets_dense _ hD hdense
  obtain ⟨hqP, w, hwl, hsub⟩ := ZFSet.mem_sep.mp hqD
  obtain ⟨R, -, -, rfl⟩ := mem_iterP.mp hqP
  rw [rd_st] at hsub
  have hwX : w ∈ genNodes N H := (hX w).mpr fun p hp ↦ by
    obtain ⟨r, hrH, hrp, hrq⟩ := hH.directed hp hqH
    obtain ⟨Tp, -, -, rfl⟩ := mem_iterP.mp (hHP hp)
    obtain ⟨R', -, hR'c, rfl⟩ := mem_iterP.mp (hHP hrH)
    obtain ⟨-, -, -, -, hR'p⟩ := iterPoset_le_st.mp hrp
    obtain ⟨-, -, -, -, hR'q⟩ := iterPoset_le_st.mp hrq
    exact en_mem_st.mpr (hR'p (CappedNorm.mem_of_subset_cone hR'c.tree (hR'q.trans hsub)))
  refine ⟨w, hwX, hwl, fun t ht htl ↦ ?_⟩
  have htR : t ∈ R := en_mem_st.mp ((hX t).mp ht _ hqH)
  exact ((CappedNorm.prefix_of_comparable (hsub htR).2 (by omega)).eq_of_length
    (by omega)).symm

/-- The node of length `k` of the generic branch. -/
noncomputable def genNode (N : CTM.{u}) (H : Set ZFSet.{u}) (k : ℕ) : List ℕ := by
  classical
  exact if h : ∃ s ∈ genNodes N H, s.length = k then h.choose else []

theorem genNode_spec (hH : IsGeneric (iterPoset N.carrier) H) (k : ℕ) :
    genNode N H k ∈ genNodes N H ∧ (genNode N H k).length = k := by
  have h : ∃ s ∈ genNodes N H, s.length = k := by
    obtain ⟨s, hs, hl, -⟩ := genNodes_level hH k
    exact ⟨s, hs, hl⟩
  rw [genNode, dif_pos h]
  exact h.choose_spec

theorem eq_genNode (hH : IsGeneric (iterPoset N.carrier) H) {t : List ℕ}
    (ht : t ∈ genNodes N H) : t = genNode N H t.length := by
  obtain ⟨s, -, -, hu⟩ := genNodes_level hH t.length
  obtain ⟨h1, h2⟩ := genNode_spec hH t.length
  exact (hu t ht rfl).trans (hu _ h1 h2).symm

/-- The generic slalom: the option chosen at level `k` by the generic branch. -/
noncomputable def genSlalom (N : CTM.{u}) (H : Set ZFSet.{u}) (k : ℕ) : Finset ℕ :=
  fs ((genNode N H (k + 1)).getD k 0)

/-- The generic slalom is a slalom: its option at level `k` has at most `2^{B_k}` words. -/
theorem genSlalom_isSlalom (hH : IsGeneric (iterPoset N.carrier) H) :
    IsSlalom (genSlalom N H) := by
  intro k
  obtain ⟨hs, hl⟩ := genNode_spec hH (k + 1)
  obtain ⟨T, -, hTc, he⟩ := mem_iterP.mp (hH.subset hH.one_mem)
  have hm := (mem_rd_genBranch hH.subset _).mp hs _ hH.one_mem
  rw [he] at hm
  have hsT : genNode N H (k + 1) ∈ T := en_mem_st.mp hm
  have hopt := CappedNorm.mem_full_iff_getD.mp (hTc.tree.full hsT) k (by omega)
  have h2 := ((mem_paperOpts_iff FilterMiller.code codeInj fs fs_code code_fs).mp hopt)
  exact (mem_allOpts_iff.mp h2).2

/-- The generic slalom belongs to the generic extension. -/
theorem genSlalom_slalomIn (hH : IsGeneric (iterPoset N.carrier) H) :
    SlalomIn (N.extend (iterPoset N.carrier) hH).carrier (genSlalom N H) := by
  have hgs : genericSet (iterPoset N.carrier) H ∈ (N.extend (iterPoset N.carrier) hH).carrier :=
    genericSet_mem_genericExtension _ hH.toIsFilter
  have hx : genBranch (iterPoset N.carrier) H ∈ (N.extend (iterPoset N.carrier) hH).carrier :=
    sep_mem_of_definable (by zfdef) omega_mem
  have hX : Real (N.extend (iterPoset N.carrier) hH).carrier (genNodes N H) := real_rd hx
  have h : DefinablePred (N.extend (iterPoset N.carrier) hH).carrier (fun ρ ↦
      ∃ s : List ℕ, s ∈ genNodes N H ∧ s.length = (de (ℕ × ℕ) (ρ 0)).1 + 1 ∧
        (de (ℕ × ℕ) (ρ 0)).2 ∈ fs (s.getD (de (ℕ × ℕ) (ρ 0)).1 0)) := by
    rdef [Term.nodeLen, Term.nodeGet]
  have heq : slalomGraph (genSlalom N H) =
      {p : ℕ × ℕ | ∃ s : List ℕ, s ∈ genNodes N H ∧ s.length = p.1 + 1 ∧
        p.2 ∈ fs (s.getD p.1 0)} := by
    ext ⟨k, w⟩
    change w ∈ genSlalom N H k ↔ _
    constructor
    · intro hw
      obtain ⟨h1, h2⟩ := genNode_spec hH (k + 1)
      exact ⟨_, h1, h2, hw⟩
    · rintro ⟨s, hs, hl, hw⟩
      rw [eq_genNode hH hs, hl] at hw
      exact hw
  unfold SlalomIn
  rw [heq]
  exact STerm.real (h.of_iff fun _ _ ↦ Iff.rfl)

/-- At every coordinate `α < ω₂`, the paper's iteration adds a generic slalom over the model of
the stage `α`: a slalom in the sense of core `IsSlalom` that belongs to the final model. -/
theorem iterSpec_exists_slalom {M : CTM.{u}} {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) {α : ZFSet.{u}}
    (hα : α ∈ aleph2In M.carrier) :
    ∃ H, ∃ hH : IsGeneric (iterPoset (M.extend _ (generic_upTo hG hα)).carrier) H,
      ((M.extend _ (generic_upTo hG hα)).extend _ hH).carrier ⊆ (M.extend _ hG).carrier ∧
      IsSlalom (genSlalom (M.extend _ (generic_upTo hG hα)) H) ∧
      SlalomIn (M.extend _ hG).carrier (genSlalom (M.extend _ (generic_upTo hG hα)) H) := by
  obtain ⟨H, hH, hsub⟩ := exists_step hG hα
  have heq : (csIterStageQ M (iterSpec M) hα).eval (generic_upTo hG hα) =
      iterPoset (M.extend _ (generic_upTo hG hα)).carrier :=
    iterSpec_supplies M (Φ := fun N Q ↦ Q = iterPoset N.carrier) (fun _ ↦ rfl) α hα _ rfl _
      (csIterStageQ_QP _ hα) (csIterStageQ_Qle _ hα) (csIterStageQ_Qone _ hα) _
      (generic_upTo hG hα)
  have key : ∀ Q : ForcingPoset (M.extend _ (generic_upTo hG hα)).carrier,
      Q = iterPoset (M.extend _ (generic_upTo hG hα)).carrier → ∀ hQ : IsGeneric Q H,
      ((M.extend _ (generic_upTo hG hα)).extend Q hQ).carrier ⊆ (M.extend _ hG).carrier →
      ∃ H, ∃ hH : IsGeneric (iterPoset (M.extend _ (generic_upTo hG hα)).carrier) H,
        ((M.extend _ (generic_upTo hG hα)).extend _ hH).carrier ⊆ (M.extend _ hG).carrier ∧
        IsSlalom (genSlalom (M.extend _ (generic_upTo hG hα)) H) ∧
        SlalomIn (M.extend _ hG).carrier (genSlalom (M.extend _ (generic_upTo hG hα)) H) := by
    rintro Q rfl hQ hs
    exact ⟨H, hQ, hs, genSlalom_isSlalom hQ, hs (genSlalom_slalomIn hQ)⟩
  exact key _ heq hH hsub

end E1154.CTM.Iterand
