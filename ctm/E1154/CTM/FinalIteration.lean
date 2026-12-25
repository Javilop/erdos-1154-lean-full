import Mathlib
import TopologyByExample.Forcing.Constructible.Axioms
import E1154.CTM.FinalReflect
import E1154.CTM.FinalTheorem
import E1154.CTM.IterandReflect
import E1154.CTM.IterandSlalom
import E1154.CTM.ShearIn

/-!
# The assembly for the paper's iteration (WP3)

The final model `M[G]` of the countable support iteration `iterSpec M` of length `ω₂` over a
countable transitive model `M` of CH (WP2), with its stages `M[G_α]` and the generic slaloms
(`iterStages`).
- `iterStages_reflect`: Lemma `reflect`, from WP2's `iterSpec_reflect_stage` and
  `reflect_of_stages`.
- `iterStages_isSlalom`, `iterStages_slalomIn`: the slaloms, from WP2's `iterSpec_exists_slalom`.
- `iterStages_trap`: Proposition `tail` at a stage, from `trapAt_of` (`AssemblyTail`), WP1's
  `shearClosed_of_model`, and the forcing inputs `TailInputs` (WP5's `TableLemmaIn`, WP2's
  `TailGeneric`) for a coding of the stage.
- `dichotomyIn_iteration`: `DichotomyIn M[G]`.
- `consistentWithZFC_of_inputs`: topology-by-example's `ConsistentWithZFC` for the dichotomy
  with Mathlib's `dimH`. Its only hypothesis is the remaining inputs, for every such `M[G]`:
  Ren–Wang inside `M[G]`, closure of the reals of `M[G]` under `x ↦ x - ⌊x⌋`, and `TailInputs`.
  The model of CH is `exists_ctm_ch_constructible` and the generic filter is `exists_generic`.

Search record: glue between our modules and WP2's (`IterandReflect`, `IterandSlalom`);
topology-by-example's `exists_ctm_ch_constructible`, `exists_generic`, `upTo_subset`.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing ProperIteration ForcingToolkit.CTM Erdos1154 E1154

variable {M : CTM.{u}} {G : Set ZFSet.{u}}

/-- The stage indices: the ordinals `α < ω₂` of the ground model. -/
abbrev Stage (M : CTM.{u}) : Type (u + 1) := {α : ZFSet.{u} // α ∈ aleph2In M.carrier}

/-- The model of the stage `α`. -/
noncomputable abbrev stageModel
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M) :
    CTM.{u} :=
  M.extend _ (generic_upTo hG θ.2)

/-- The generic slalom added over the stage `α`. -/
noncomputable def stageSlalom
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M) :
    ℕ → Finset ℕ :=
  genSlalom (stageModel hG θ) (iterSpec_exists_slalom hG θ.2).choose

/-- The stages of the iteration inside its final model. -/
noncomputable def iterStages
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) :
    StagesIn (view (M.extend _ hG).carrier) :=
  stagesOf (fun θ : Stage M => (stageModel hG θ).carrier) (stageSlalom hG)

theorem iterStages_reflect (hCH : CHIn M.carrier)
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) :
    (iterStages hG).Reflect := by
  haveI : ∀ θ : Stage M, TransitiveModel (stageModel hG θ).carrier := fun _ => inferInstance
  exact reflect_of_stages (N := (M.extend _ hG).carrier) (M := view (M.extend _ hG).carrier)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun θ : Stage M => (stageModel hG θ).carrier) (fun θ => upTo_subset hG θ.2) (stageSlalom hG)
    (fun f B hf hfun hdom hran hB hBω => by
      obtain ⟨α, hα, hBα, hrα⟩ := iterSpec_reflect_stage hCH hG hf hfun hdom hran hB hBω
      exact ⟨⟨α, hα⟩, hBα, hrα⟩)

theorem iterStages_isSlalom
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M) :
    IsSlalom ((iterStages hG).slalom θ) :=
  (iterSpec_exists_slalom hG θ.2).choose_spec.choose_spec.2.1

theorem iterStages_slalomIn
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M) :
    SlalomIn (M.extend _ hG).carrier ((iterStages hG).slalom θ) :=
  (iterSpec_exists_slalom hG θ.2).choose_spec.choose_spec.2.2

/-- The forcing inputs of Proposition `tail` at a stage: a coding `K` of the stage model with
WP5's table lemma and WP2's genericity statement. -/
def TailInputs (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G)
    (θ : Stage M) : Prop :=
  ∃ K : Coding, (∀ Y, K.pairs Y ↔ Set2In (stageModel hG θ).carrier Y) ∧
    (∀ c, K.lineCode c ↔ LineCodeIn (stageModel hG θ).carrier c) ∧
    (∀ e, K.planeCode e ↔ PlaneCodeIn (stageModel hG θ).carrier e) ∧ TableLemmaIn K ∧
    ∀ x ∈ RealsIn (M.extend _ hG).carrier, 0 ≤ x → x < 1 → x ∉ Zset (stageSlalom hG θ) →
      ∀ (Y : Set (ℝ × ℝ)) (C : ℝ) (c : LineCode), K.pairs Y → K.lineCode c → 0 < C →
        Y ⊆ box C → TailGeneric K x Y C c

theorem iterStages_trap
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M)
    (hT : TailInputs hG θ)
    (hX : ∀ x ∈ RealsIn (M.extend _ hG).carrier, x - ⌊x⌋ ∈ RealsIn (M.extend _ hG).carrier) :
    (iterStages hG).Trap θ := by
  obtain ⟨K, hKp, hK1, hK2, hTL, hgen⟩ := hT
  exact trap_of_trapAt (iterStages hG) θ K hK1 hK2 hKp
    (trapAt_of K _ _ hTL (shearClosed_of_model (N := (stageModel hG θ).carrier) K hKp hK2)
      hgen hX)

/-- **The dichotomy in the final model of the iteration.** -/
theorem dichotomyIn_iteration (hCH : CHIn M.carrier)
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G)
    (hrw : RenWangIn (M.extend _ hG).carrier) (htrap : ∀ θ : Stage M, (iterStages hG).Trap θ) :
    DichotomyIn (M.extend _ hG).carrier :=
  dichotomyIn_of hrw (iterStages hG) htrap (iterStages_reflect hCH hG) (iterStages_isSlalom hG)
    (iterStages_slalomIn hG)

/-- **The consistency certificate**, from the remaining inputs in every final model of the
iteration over a countable transitive model of CH. -/
noncomputable def consistentWithZFC_of_inputs
    (h : ∀ (M : CTM.{0}), CHIn M.carrier → ∀ (G : Set ZFSet.{0})
      (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G),
      RenWangIn (M.extend _ hG).carrier ∧
      (∀ x ∈ RealsIn (M.extend _ hG).carrier, x - ⌊x⌋ ∈ RealsIn (M.extend _ hG).carrier) ∧
      ∀ θ : Stage M, TailInputs hG θ) :
    ConsistentWithZFC DimDichotomy :=
  consistentWithZFC_of (by
    obtain ⟨M, hCH⟩ := exists_ctm_ch_constructible.{0}
    obtain ⟨G, hG, -⟩ := exists_generic M (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _))
      (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)).one_mem_P
    obtain ⟨hrw, hX, hT⟩ := h M hCH G hG
    exact ⟨M.extend _ hG, dichotomyIn_iteration hCH hG hrw fun θ =>
      iterStages_trap hG θ (hT θ) hX⟩)

end E1154.CTM.Iterand
