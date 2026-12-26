import E1154.CTM.FinalCertificate
import E1154.CTM.Definable.TableLemmaInQ
import E1154.CTM.AssemblyQ

/-!
# The consistency certificate with rational witnesses (WP3b)

`FinalCertificate.lean` with the rational interfaces of `AssemblyQ.lean`: WP5's table lemma in
its rational form (`tableLemmaInQ_ctm`) and the forcing input `TailGenericQ` at rational box
constants. The remaining hypotheses are Ren–Wang in every countable transitive model and
`TailGenericQ` at the stages, which is what the definable dense set of Proposition `tail` gives
(`TailDensityQ.lean`).

Search record (26 Dec 2026): `FinalIteration` (`TailInputs`, `iterStages_trap`,
`consistentWithZFC_of_inputs`, `dichotomyIn_iteration`) copied with the rational interfaces;
core `AssemblyQ` (`trapAt_ofQ`).
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing FilterMiller ProperIteration ForcingToolkit.CTM Erdos1154 E1154

variable {M : CTM.{u}} {G : Set ZFSet.{u}}

/-- The forcing inputs of Proposition `tail` at a stage, rational form. -/
def TailInputsQ (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G)
    (θ : Stage M) : Prop :=
  ∃ K : Coding, (∀ Y, K.pairs Y ↔ Set2In (stageModel hG θ).carrier Y) ∧
    (∀ c, K.lineCode c ↔ LineCodeIn (stageModel hG θ).carrier c) ∧
    (∀ e, K.planeCode e ↔ PlaneCodeIn (stageModel hG θ).carrier e) ∧ TableLemmaInQ K ∧
    ∀ x ∈ RealsIn (M.extend _ hG).carrier, 0 ≤ x → x < 1 → x ∉ Zset (stageSlalom hG θ) →
      ∀ (Y : Set (ℝ × ℝ)) (C : ℚ) (c : LineCode), K.pairs Y → K.lineCode c → 0 < C →
        Y ⊆ box C → TailGenericQ K x Y C c

theorem iterStages_trapQ
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M)
    (hT : TailInputsQ hG θ) : (iterStages hG).Trap θ := by
  obtain ⟨K, hKp, hK1, hK2, hTL, hgen⟩ := hT
  exact trap_of_trapAt (iterStages hG) θ K hK1 hK2 hKp
    (trapAt_ofQ K _ _ hTL (shearClosed_of_model (N := (stageModel hG θ).carrier) K hKp hK2)
      hgen fun _ hx => realsIn_sub_floor hx)

/-- **The consistency certificate**, rational form, from the remaining inputs in every final
model of the iteration over a countable transitive model of CH. -/
noncomputable def consistentWithZFC_of_inputsQ
    (h : ∀ (M : CTM.{0}), CHIn M.carrier → ∀ (G : Set ZFSet.{0})
      (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G),
      RenWangIn (M.extend _ hG).carrier ∧ ∀ θ : Stage M, TailInputsQ hG θ) :
    ConsistentWithZFC DimDichotomy :=
  consistentWithZFC_of (by
    obtain ⟨M, hCH⟩ := exists_ctm_ch_constructible.{0}
    obtain ⟨G, hG, -⟩ := exists_generic M (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _))
      (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)).one_mem_P
    obtain ⟨hrw, hT⟩ := h M hCH G hG
    exact ⟨M.extend _ hG, dichotomyIn_iteration hCH hG hrw fun θ => iterStages_trapQ hG θ (hT θ)⟩)

/-- **The consistency certificate from Ren–Wang and `TailGenericQ`.** -/
noncomputable def consistentWithZFC_of_renWang_tailQ (hRW : ∀ N : CTM.{0}, RenWangIn N.carrier)
    (hgen : ∀ (M : CTM.{0}), CHIn M.carrier → ∀ (G : Set ZFSet.{0})
      (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M),
      ∀ x ∈ RealsIn (M.extend _ hG).carrier, 0 ≤ x → x < 1 → x ∉ Zset (stageSlalom hG θ) →
      ∀ (Y : Set (ℝ × ℝ)) (C : ℚ) (c : LineCode), Set2In (stageModel hG θ).carrier Y →
        LineCodeIn (stageModel hG θ).carrier c → 0 < C → Y ⊆ box C →
        TailGenericQ (codingIn (stageModel hG θ).carrier) x Y C c) :
    ConsistentWithZFC DimDichotomy :=
  consistentWithZFC_of_inputsQ fun M hCH G hG =>
    ⟨hRW _, fun θ => ⟨codingIn _, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
      tableLemmaInQ_ctm _, hgen M hCH G hG θ⟩⟩

end E1154.CTM.Iterand
