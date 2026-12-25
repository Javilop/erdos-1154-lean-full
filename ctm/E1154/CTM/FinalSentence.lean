import Mathlib
import E1154.CTM.FinalDim
import E1154.CTM.Interfaces
import TopologyByExample.Forcing.Bridge.Basic

/-!
# The dichotomy as one sentence of set theory (WP3, S19)

`dichoT` says, in a transitive model `T`, that every subring of the reals of `T` has code
dimension `0` or `1` in `T` (`dichoT_iff`); for subfields this follows, as a subfield is a subring.
Its universal closure is a sentence `e1154Sentence` with
`Satisfies N e1154Sentence ↔ DichotomyIn N` for every transitive model `N` (`e1154Sentence_iff`).
Read in `Set.univ`, `DichotomyIn` is the statement with Mathlib's `dimH`
(`dichotomyIn_univ_iff`), so `consistentWithZFC_of` turns one countable transitive model of
the dichotomy into topology-by-example's `ConsistentWithZFC` certificate.

## Search record (25 Dec 2026)

The closure pattern is the one of topology-by-example@`bc1c08a`
(`Bridge/AgreementInSyntax.lean`, `exists_sentence`; `Axioms/Independence/SparseAgreement.lean`),
reused through `PureFormula.exists_formula`, `closeAll`, `isSentence_closeAll`, `realize_closeAll`.
The formulas are those of `FinalSyntax`, `FinalReals`, `FinalDim`.
-/

universe u

namespace E1154.CTM

open TopologyByExample.Forcing ForcingToolkit.CTM UF

/-- Every subring of the reals of the model has code dimension `0` or `1`. -/
def RingDichotomyIn (N : Set ZFSet.{u}) : Prop :=
  ∀ R : Subring ℝ, SetIn N (R : Set ℝ) →
    codeDimIn N (R : Set ℝ) = 0 ∨ codeDimIn N (R : Set ℝ) = 1

theorem dichotomyIn_iff_ring (N : Set ZFSet.{u}) : DichotomyIn N ↔ RingDichotomyIn N :=
  ⟨fun h => h.1, fun h => ⟨h, fun F hF => h F.toSubring hF⟩⟩

/-- The dichotomy; a closed formula. Some `w` is `ω`, and every `r` coding a subring has
`codeDim = 0` or `codeDim = 1`. -/
def dichoT : UF :=
  UF.ex (UF.and (UF.isOmega 0) (UF.all (UF.imp (ringT.at_ [1, 0])
    (UF.or (dim0T.at_ [1, 0]) (dim1T.at_ [1, 0])))))

theorem dichoT_iff {T : Set ZFSet.{u}} [TransitiveModel T] (ρ : ℕ → ZFSet.{u}) :
    dichoT.eval T ρ ↔ DichotomyIn T := by
  rw [dichotomyIn_iff_ring]
  simp only [dichoT, UF.eval_ex, UF.eval_and, UF.eval_isOmega, UF.eval_all, UF.eval_imp,
    UF.eval_or, UF.eval_at, envCons_zero]
  have hω : ∀ r : ZFSet.{u}, (fun v => envCons r (envCons ZFSet.omega ρ)
      ([1, 0].getD v 0)) 0 = ZFSet.omega := fun r => by simp
  have key : (∀ r ∈ T, ringT.eval T (fun v => envCons r (envCons ZFSet.omega ρ) ([1, 0].getD v 0)) →
      dim0T.eval T (fun v => envCons r (envCons ZFSet.omega ρ) ([1, 0].getD v 0)) ∨
      dim1T.eval T (fun v => envCons r (envCons ZFSet.omega ρ) ([1, 0].getD v 0))) ↔
      RingDichotomyIn T := by
    constructor
    · intro h R hR
      have hr := h _ hR
      rw [ringT_iff _ (hω _), dim0T_iff _ (hω _) (S := (R : Set ℝ)) (by simp),
        dim1T_iff _ (hω _) (S := (R : Set ℝ)) (by simp)] at hr
      exact hr ⟨R, by simp⟩
    · rintro h r hr hring
      rw [ringT_iff _ (hω _)] at hring
      obtain ⟨R, hR⟩ := hring
      simp only [List.getD_cons_zero, List.getD_cons_succ, envCons_zero] at hR
      subst hR
      rw [dim0T_iff _ (hω _) (S := (R : Set ℝ)) (by simp),
        dim1T_iff _ (hω _) (S := (R : Set ℝ)) (by simp)]
      exact h R hr
  constructor
  · rintro ⟨w, -, rfl, h⟩
    exact key.mp h
  · intro h
    exact ⟨ZFSet.omega, TransitiveModel.omega_mem, rfl, key.mpr h⟩

/-- One closed sentence expresses the dichotomy in every transitive model. -/
theorem exists_sentence : ∃ φ : ZFFormula, φ.IsSentence ∧
    ∀ M : Set ZFSet.{0}, ∀ [TransitiveModel M], (Satisfies M φ ↔ DichotomyIn M) := by
  obtain ⟨φ, hφ⟩ := (UF.pure.{0} dichoT).exists_formula
  refine ⟨_, isSentence_closeAll φ, fun M _ ↦ ?_⟩
  exact realize_closeAll (TransitiveModel.nonempty (M := M)) φ.freeBound φ (DichotomyIn M)
    (fun ρ hρ => (hφ M TransitiveModel.trans ρ hρ).trans (dichoT_iff ρ)) (fun _ ↦ ∅)
    (fun _ ↦ TransitiveModel.empty_mem M)

/-- The sentence of the dichotomy. -/
noncomputable def e1154Sentence : ZFFormula := exists_sentence.choose

theorem e1154Sentence_isSentence : e1154Sentence.IsSentence := exists_sentence.choose_spec.1

theorem e1154Sentence_iff (N : Set ZFSet.{0}) [TransitiveModel N] :
    Satisfies N e1154Sentence ↔ DichotomyIn N :=
  exists_sentence.choose_spec.2 N

/-- The statement, with Mathlib's Hausdorff dimension: every subring and every subfield of `ℝ`
has dimension `0` or `1`. -/
def DimDichotomy : Prop :=
  (∀ R : Subring ℝ, dimH (R : Set ℝ) = 0 ∨ dimH (R : Set ℝ) = 1) ∧
    (∀ F : Subfield ℝ, dimH (F : Set ℝ) = 0 ∨ dimH (F : Set ℝ) = 1)

/-- One countable transitive model of the dichotomy certifies that the dichotomy is consistent
with ZFC. -/
noncomputable def consistentWithZFC_of (h : ∃ M : CTM.{0}, DichotomyIn M.carrier) :
    ConsistentWithZFC DimDichotomy where
  sentence := e1154Sentence
  isSentence := e1154Sentence_isSentence
  faithful := (e1154Sentence_iff Set.univ).trans dichotomyIn_univ_iff
  model := by
    obtain ⟨M, hM⟩ := h
    exact ⟨M, (e1154Sentence_iff M.carrier).mpr hM⟩

end E1154.CTM
