import TopologyByExample.Forcing.ProperIteration.Continuum
import E1154.CTM.IterandProper

/-!
# The iteration of the iterand: `ℵ₂`-chain condition, alephs and `𝔠 = ℵ₂` (WP2, S7-S8)

The countable support iteration of length `ω₂` of the paper's tree forcing over a countable
transitive model `M` is `(iterDescribed M.carrier).spec` (`BoundedQSet.Described.spec`, with an
empty bookkeeping parameter: every stage forces with the tree forcing of the current model).

Every iterand satisfies the isomorphism condition (`IterandProper.iterPoset_isPic`, supplied to
all stages by `Described.supplies_spec`), and every iterand adds a real: the nodes lying in every
condition of the generic filter form a subset of `ω` outside the ground model (`genBranch`). With
`CH` in `M`, topology-by-example's theorems on such iterations give the `ℵ₂`-chain condition
(`AllPic.aleph2CC`), the preservation of all alephs (`AllPic.alephNatIn_eq`) and
`𝔠 = ℵ₂` in the final model (`AllPic.continuumEqAleph2In`).

## Search record (25 Dec 2026)

Reused from topology-by-example@bc1c08a (read with `gh api`, built only in CI):
* `Described.spec`, `Described.supplies_spec` (`BoundedQSet/Formula.lean`), `Supplies`,
  `csIterStageQ_QP`, `csIterStageQ_Qle`, `csIterStageQ_Qone` and the pattern of `allPic_mix`
  (`ProperIteration/Alternate.lean`, `Iteration/CountableSupport.lean`);
* `AllPic.aleph2CC`, `AllPic.alephNatIn_eq` (`ProperIteration/Stages.lean`),
  `AllPic.continuumEqAleph2In` (`ProperIteration/Continuum.lean`), `AddsReal`, `AddsRealAt`;
* `genericSet`, `mem_genericSet`, `genericSet_mem_genericExtension`, `IsGeneric.meets_dense`,
  `IsFilter.directed` (`Layer008`, `Layer009`), and the pattern of `addsReal_of_function`
  (`ProperIteration/Iterands.lean`).

New here: `genBranch`, `iterPoset_addsReal`, `iterSpec` and its properties.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TransitiveModel FilterMiller ProperIteration

/-! ### The generic branch adds a real -/

/-- The code of the generic branch: the nodes lying in every condition of the generic
filter. -/
noncomputable def genBranch {M : Set ZFSet.{u}} [TransitiveModel M] (Q : ForcingPoset M)
    (H : Set ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z ↦ ∀ p ∈ genericSet Q H, z ∈ p) ZFSet.omega

theorem mem_rd_genBranch {M : Set ZFSet.{u}} [TransitiveModel M] {Q : ForcingPoset M}
    {H : Set ZFSet.{u}} (hH : H ⊆ Q.P) (s : List ℕ) :
    s ∈ rd (List ℕ) (genBranch Q H) ↔ ∀ p ∈ H, (en s : ZFSet.{u}) ∈ p := by
  show en s ∈ genBranch Q H ↔ _
  rw [genBranch, ZFSet.mem_sep]
  simp only [en_mem_omega, true_and]
  exact forall_congr' fun p ↦ imp_congr_left (mem_genericSet hH)

/-- The paper's tree forcing adds a real over every countable transitive model. -/
theorem iterPoset_addsReal (N : CTM.{u}) : AddsReal N (iterPoset N.carrier) := by
  intro H hH
  have hgs : genericSet (iterPoset N.carrier) H ∈ (N.extend (iterPoset N.carrier) hH).carrier :=
    genericSet_mem_genericExtension _ hH.toIsFilter
  refine ⟨genBranch (iterPoset N.carrier) H, sep_mem_of_definable (by zfdef) omega_mem,
    ZFSet.sep_subset, fun hx ↦ ?_⟩
  have hHP : H ⊆ (iterPoset N.carrier).P := hH.subset
  have hX := mem_rd_genBranch hHP
  have hXr : Real N.carrier (rd (List ℕ) (genBranch (iterPoset N.carrier) H)) := real_rd hx
  have hDdef : DefinablePred N.carrier (fun ρ ↦ ∃ s : List ℕ,
      (s ∈ rd (List ℕ) (genBranch (iterPoset N.carrier) H) ∧ ¬ s ∈ rd (List ℕ) (ρ 0)) ∨
      (¬ s ∈ rd (List ℕ) (genBranch (iterPoset N.carrier) H) ∧ s ∈ rd (List ℕ) (ρ 0) ∧
        rd (List ℕ) (ρ 0) ⊆ CappedNorm.cone (rd (List ℕ) (ρ 0)) s)) := by
    rdef [sterm_cone]
  have hD : ZFSet.sep (fun y ↦ ∃ s : List ℕ,
      (s ∈ rd (List ℕ) (genBranch (iterPoset N.carrier) H) ∧ ¬ s ∈ rd (List ℕ) y) ∨
      (¬ s ∈ rd (List ℕ) (genBranch (iterPoset N.carrier) H) ∧ s ∈ rd (List ℕ) y ∧
        rd (List ℕ) y ⊆ CappedNorm.cone (rd (List ℕ) y) s)) (iterP N.carrier) ∈ N.carrier :=
    sep_mem_of_definable (hDdef.of_iff fun _ _ ↦ Iff.rfl) iterP_mem
  have hdense : (iterPoset N.carrier).IsDense (ZFSet.sep (fun y ↦ ∃ s : List ℕ,
      (s ∈ rd (List ℕ) (genBranch (iterPoset N.carrier) H) ∧ ¬ s ∈ rd (List ℕ) y) ∨
      (¬ s ∈ rd (List ℕ) (genBranch (iterPoset N.carrier) H) ∧ s ∈ rd (List ℕ) y ∧
        rd (List ℕ) y ⊆ CappedNorm.cone (rd (List ℕ) y) s)) (iterP N.carrier)) := by
    intro p hp
    obtain ⟨T, hT, hTc, rfl⟩ := mem_iterP.mp hp
    obtain ⟨w, -, o₁, o₂, hne, h₁, h₂⟩ := hTc.exists_branching
    have hcone {v : List ℕ} (hv : v ∈ T) :
        (st (CappedNorm.cone T v) : ZFSet.{u}) ∈ iterP N.carrier ∧
          (iterPoset N.carrier).Le (st (CappedNorm.cone T v)) (st T) :=
      ⟨mem_iterP.mpr ⟨_, real_cone hT v, hTc.cone hv, rfl⟩,
        iterPoset_le_st.mpr ⟨real_cone hT v, hT, hTc.cone hv, hTc, CappedNorm.cone_subset⟩⟩
    have hsnoc : ¬ (w ++ [o₂] <+: w ++ [o₁] ∨ w ++ [o₁] <+: w ++ [o₂]) := by
      rintro (h | h)
      · exact hne (CappedNorm.snoc_inj (h.eq_of_length (by simp))).2.symm
      · exact hne (CappedNorm.snoc_inj (h.eq_of_length (by simp))).2
    by_cases h : w ++ [o₂] ∈ rd (List ℕ) (genBranch (iterPoset N.carrier) H)
    · refine ⟨_, ZFSet.mem_sep.mpr ⟨(hcone h₁).1, w ++ [o₂], .inl ⟨h, ?_⟩⟩, (hcone h₁).2⟩
      rw [rd_st]
      exact fun hm ↦ hsnoc hm.2
    · refine ⟨_, ZFSet.mem_sep.mpr ⟨(hcone h₂).1, w ++ [o₂], .inr ⟨h, ?_, ?_⟩⟩, (hcone h₂).2⟩
      · rw [rd_st]
        exact ⟨h₂, .inl (List.prefix_refl _)⟩
      · rw [rd_st]
        exact fun t ht ↦ ⟨ht, ht.2⟩
  obtain ⟨q, hqH, hqD⟩ := hH.meets_dense _ hD hdense
  obtain ⟨hqP, s, hs⟩ := ZFSet.mem_sep.mp hqD
  obtain ⟨T', -, -, rfl⟩ := mem_iterP.mp hqP
  rw [rd_st] at hs
  rcases hs with ⟨hsx, hsT⟩ | ⟨hsx, -, hsub⟩
  · exact hsT (en_mem_st.mp ((hX s).mp hsx _ hqH))
  · refine hsx ((hX s).mpr fun p hp ↦ ?_)
    obtain ⟨r, hrH, hrp, hrq⟩ := hH.directed hp hqH
    have hp' : p ∈ iterP N.carrier := hHP hp
    have hr' : r ∈ iterP N.carrier := hHP hrH
    obtain ⟨Tp, -, -, rfl⟩ := mem_iterP.mp hp'
    obtain ⟨R, -, hRc, rfl⟩ := mem_iterP.mp hr'
    obtain ⟨-, -, -, -, hRp⟩ := iterPoset_le_st.mp hrp
    obtain ⟨-, -, -, -, hRq⟩ := iterPoset_le_st.mp hrq
    exact en_mem_st.mpr (hRp (CappedNorm.mem_of_subset_cone hRc.tree (hRq.trans hsub)))

/-! ### The iteration -/

/-- The countable support iteration of length `ω₂` of the paper's tree forcing. -/
noncomputable def iterSpec (M : CTM.{u}) : CSIterSpec M (aleph2In M.carrier) :=
  (iterDescribed M.carrier).spec (empty_mem M.carrier)

/-- Every iterand of the iteration is the tree forcing of the model of its stage. -/
theorem iterSpec_supplies (M : CTM.{u}) {Φ : ∀ N : CTM.{u}, ForcingPoset N.carrier → Prop}
    (h : ∀ N : CTM.{u}, Φ N (iterPoset N.carrier)) : Supplies (iterSpec M) Φ :=
  (iterDescribed M.carrier).supplies_spec _ fun N _ _ _ _ _ ↦ h N

/-- Every iterand satisfies the isomorphism condition. -/
theorem iterSpec_allPic (M : CTM.{u}) : AllPic (iterSpec M) := by
  intro γ hγ G hG
  exact iterSpec_supplies M (Φ := fun N Q ↦ IsPicIn N.carrier Q) (fun _ ↦ iterPoset_isPic)
    γ hγ _ rfl _ (csIterStageQ_QP _ hγ) (csIterStageQ_Qle _ hγ) (csIterStageQ_Qone _ hγ) G hG

/-- Every iterand adds a real. -/
theorem iterSpec_addsRealAt (M : CTM.{u}) (β : ZFSet.{u}) : AddsRealAt (iterSpec M) β := by
  intro hβ K hK
  exact iterSpec_supplies M (Φ := fun N Q ↦ AddsReal N Q) iterPoset_addsReal
    β hβ _ rfl _ (csIterStageQ_QP _ hβ) (csIterStageQ_Qle _ hβ) (csIterStageQ_Qone _ hβ) K hK

variable {M : CTM.{u}} (hCH : CHIn M.carrier)

include hCH

/-- Under `CH` in the ground model, the iteration has the `ℵ₂`-chain condition. -/
theorem iterSpec_aleph2CC :
    HasAleph2CC M.carrier (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) :=
  (iterSpec_allPic M).aleph2CC hCH

variable {G : Set ZFSet.{u}} (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G)

/-- Under `CH` in the ground model, the iteration preserves all alephs. -/
theorem iterSpec_alephNatIn_eq (n : ℕ) :
    alephNatIn (M.extend _ hG).carrier n = alephNatIn M.carrier n :=
  (iterSpec_allPic M).alephNatIn_eq hCH hG n

/-- Under `CH` in the ground model, `𝔠 = ℵ₂` in the final model. -/
theorem iterSpec_continuumEqAleph2In : ContinuumEqAleph2In (M.extend _ hG).carrier :=
  (iterSpec_allPic M).continuumEqAleph2In hCH hG fun α hα ↦
    ⟨α, hα, fun _ h ↦ h, iterSpec_addsRealAt M α⟩

end E1154.CTM.Iterand
