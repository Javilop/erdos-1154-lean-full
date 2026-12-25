import E1154.CTM.IterandSpec

/-!
# The iterand against topology-by-example's `TreeIteration` interface (WP2, toward step 2 of
`TailGeneric`)

topology-by-example@bc1c08a develops fusion for countable support iterations of tree forcings
for its class `TreeIteration` (`TreeIteration/Fusion.lean` `treeIterFusion`,
`TreeIteration/ScheduleFusion.lean` `treeIter_fusion_meet`, with the dovetailed protection of
`ScheduleHistory`): this is the paper's §5.3. This file proves the fields of that class which the
paper's iterand satisfies, with `≤ₙ` the capped-norm order `LeN` on codes (`IterLeAt`):

* `spec`, `proper`, `poset`, `eval`: `iterSpec M`, `iterSpec_allProper`, `iterPoset`,
  `iterSpec_eval`;
* `leAt`, `le`, `refl`, `fusion`: `IterLeAt`, `IterLeAt.le`, `iterLeAt_refl`, `iterLeAt_fusion`
  (and `IterLeAt.trans`, `IterLeAt.mono`).

The two remaining fields are not available as they stand:
* `test`/`pure`/`test_iff` ask for `≤ₙ` as a pure `Δ₀` formula in `R`, `T`, `ω`, `finSeqs ω`, `n`,
  while `LeN` is arithmetical through the norms;
* `narrow` bounds the colours of an antichain below an `n`-refinement by `width n`, a function of
  `n` alone, while `LeN n` keeps every node up to the height `ell n T`, whose number depends on
  `T`.
The fusion files of `TreeIteration` do not use `narrow`; see `PROGRESS-WP2.md` for the route.

## Search record (25 Dec 2026)

Reused: `CappedNorm.fusion`, `LeN.refl`, `LeN.trans`, `LeN.mono` (`IterandTree`),
`rd_of_mem_iterP`, `iterPoset_le_st`, `mem_iterP` (`IterandPoset`, `IterandProper`),
`iterSpec_supplies`, `iterSpec_allPic` (`IterandSpec`), topology-by-example's
`AllPic.proper`, `apply_mem_codomain`, `pair_apply_mem`, `real_rd`, `sep_mem_of_definable`. The
fusion proof is the one of `IterandProper.iterPoset_isAxiomA`, stated for `IterLeAt`.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TransitiveModel FilterMiller ProperIteration

variable {N : Set ZFSet.{u}} [TransitiveModel N]

variable (N) in
/-- The `n`-th fusion order between coded conditions (`TreeIteration.leAt`). -/
def IterLeAt (n R T : ZFSet.{u}) : Prop :=
  R ∈ iterP N ∧ T ∈ iterP N ∧ pNorm.LeN (de ℕ n) (rd (List ℕ) R) (rd (List ℕ) T)

/-- Every fusion refinement is a refinement (`TreeIteration.le`). -/
theorem IterLeAt.le {n R T : ZFSet.{u}} (h : IterLeAt N n R T) : (iterPoset N).Le R T := by
  obtain ⟨hR, hT, h⟩ := h
  obtain ⟨U, hU, hUc, rfl⟩ := mem_iterP.mp hR
  obtain ⟨V, hV, hVc, rfl⟩ := mem_iterP.mp hT
  rw [rd_st, rd_st] at h
  exact iterPoset_le_st.mpr ⟨hU, hV, hUc, hVc, h.subset⟩

/-- A condition is a fusion refinement of itself (`TreeIteration.refl`). -/
theorem iterLeAt_refl {T : ZFSet.{u}} (hT : T ∈ (iterPoset N).P) (n : ZFSet.{u}) :
    IterLeAt N n T T :=
  ⟨hT, hT, CappedNorm.LeN.refl (rd_of_mem_iterP hT).2.1 _⟩

theorem IterLeAt.trans {n R S T : ZFSet.{u}} (h₁ : IterLeAt N n R S) (h₂ : IterLeAt N n S T) :
    IterLeAt N n R T :=
  ⟨h₁.1, h₂.2.1, h₁.2.2.trans (rd_of_mem_iterP h₂.2.1).2.1 h₂.2.2⟩

theorem IterLeAt.mono {k : ℕ} {R T : ZFSet.{u}} (h : IterLeAt N (zfNat (k + 1)) R T) :
    IterLeAt N (zfNat k) R T := by
  obtain ⟨hR, hT, h⟩ := h
  refine ⟨hR, hT, ?_⟩
  have e₁ : de ℕ (zfNat.{u} (k + 1)) = k + 1 := nt_zfNat (k + 1)
  have e₀ : de ℕ (zfNat.{u} k) = k := nt_zfNat k
  rw [e₁] at h
  rw [e₀]
  exact h.mono (rd_of_mem_iterP hT).2.1

/-- **Fusion** in the form of `TreeIteration.fusion`: an internal sequence of conditions, each a
fusion refinement of the previous one at its own index, has a lower bound which refines every
term at its index. -/
theorem iterLeAt_fusion {s : ZFSet.{u}} (hs : s ∈ N)
    (hf : ZFSet.IsFunc ZFSet.omega (iterPoset N).P s)
    (hd : ∀ n ∈ ZFSet.omega, IterLeAt N n (apply s (insert n n)) (apply s n)) :
    ∃ T ∈ (iterPoset N).P, ∀ n ∈ ZFSet.omega, IterLeAt N n T (apply s n) := by
  have hf' : ZFSet.IsFunc ZFSet.omega (iterP N) s := hf
  have hfun := isFunction_of_isFunc hf'
  have hde (k : ℕ) : de ℕ (zfNat.{u} k) = k := nt_zfNat k
  have hmem (k : ℕ) : apply s (zfNat.{u} k) ∈ iterP N :=
    apply_mem_codomain hf' (zfNat_mem_omega k)
  have hc (k : ℕ) : pNorm.IsCond (rd (List ℕ) (apply s (zfNat.{u} k))) :=
    (rd_of_mem_iterP (hmem k)).2.1
  have hle (k : ℕ) : pNorm.LeN k (rd (List ℕ) (apply s (zfNat.{u} (k + 1))))
      (rd (List ℕ) (apply s (zfNat.{u} k))) := by
    have h : IterLeAt N (zfNat k) (apply s (zfNat.{u} (k + 1))) (apply s (zfNat k)) :=
      hd _ (zfNat_mem_omega k)
    have h' := h.2.2
    rw [hde k] at h'
    exact h'
  obtain ⟨hqc, hq⟩ :=
    CappedNorm.fusion (f := fun k ↦ rd (List ℕ) (apply s (zfNat.{u} k))) hc hle
  have hP := iterP_mem (N := N)
  have hX : ZFSet.sep (fun x ↦ ∀ m ∈ ZFSet.omega, ∀ y ∈ iterP N, ZFSet.pair m y ∈ s → x ∈ y)
      ZFSet.omega ∈ N :=
    sep_mem_of_definable (by zfdef) omega_mem
  have hI : (⋂ m, rd (List ℕ) (apply s (zfNat.{u} m))) = rd (List ℕ) (ZFSet.sep
      (fun x ↦ ∀ m ∈ ZFSet.omega, ∀ y ∈ iterP N, ZFSet.pair m y ∈ s → x ∈ y) ZFSet.omega) := by
    ext a
    simp only [Set.mem_iInter, rd, Set.mem_ofPred_eq, ZFSet.mem_sep, en_mem_omega, true_and]
    constructor
    · intro h m hm y _ hmy
      obtain ⟨k, rfl⟩ := mem_omega_iff.mp hm
      rw [← apply_eq_of_mem hfun hmy]
      exact h k
    · intro h k
      exact h _ (zfNat_mem_omega k) _ (hmem k)
        (pair_apply_mem hfun ((dom_eq_of_isFunc hf').symm ▸ zfNat_mem_omega k))
  have hreal : Real N (⋂ m, rd (List ℕ) (apply s (zfNat.{u} m))) := by
    rw [hI]
    exact real_rd hX
  have hTP : (st (⋂ m, rd (List ℕ) (apply s (zfNat.{u} m))) : ZFSet.{u}) ∈ iterP N :=
    mem_iterP.mpr ⟨_, hreal, hqc, rfl⟩
  refine ⟨_, hTP, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  refine ⟨hTP, hmem k, ?_⟩
  rw [rd_st, hde k]
  exact hq k

/-- Every stage of the paper's iteration evaluates to the tree forcing of its model
(`TreeIteration.eval`). -/
theorem iterSpec_eval (M : CTM.{u}) {ξ : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier)
    {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert_of_mem _ hξ)) G) :
    (csIterStageQ M (iterSpec M) hξ).eval hG = iterPoset (M.extend _ hG).carrier :=
  iterSpec_supplies M (Φ := fun N Q ↦ Q = iterPoset N.carrier) (fun _ ↦ rfl) ξ hξ _ rfl _
    (csIterStageQ_QP _ hξ) (csIterStageQ_Qle _ hξ) (csIterStageQ_Qone _ hξ) _ hG

/-- Every iterand of the paper's iteration is proper (`TreeIteration.proper`). -/
theorem iterSpec_allProper (M : CTM.{u}) : CSIterAllProper M (iterSpec M) :=
  (iterSpec_allPic M).proper

end E1154.CTM.Iterand
