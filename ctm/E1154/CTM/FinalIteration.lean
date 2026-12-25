import Mathlib
import TopologyByExample.Forcing.Constructible.Axioms
import E1154.CTM.FinalReflect
import E1154.CTM.FinalTheorem
import E1154.CTM.IterandReflect
import E1154.CTM.IterandSlalom
import E1154.CTM.IterandCoord
import E1154.CTM.ShearIn
import E1154.CTM.Definable.CodingIn

/-!
# The assembly for the paper's iteration (WP3)

The final model `M[G]` of the countable support iteration `iterSpec M` of length `ω₂` over a
countable transitive model `M` of CH (WP2), with its stages `M[G_α]` and the generic slaloms
(`iterStages`).
- `iterStages_reflect`: Lemma `reflect`, from WP2's `iterSpec_reflect_stage` and
  `reflect_of_stages`.
- `iterStages_isSlalom`, `iterStages_slalomIn`: the slaloms of the coordinate generics
  `stageGeneric`, tied to `G` (`stageGeneric_spec`, from WP2's `iterSpec_exists_coord`).
- `iterStages_trap`: Proposition `tail` at a stage, from `trapAt_of` (`AssemblyTail`), WP1's
  `shearClosed_of_model` and `realsIn_sub_floor`, and the forcing inputs `TailInputs` (WP5's
  `TableLemmaIn`, WP2's `TailGeneric`) for a coding of the stage.
- `dichotomyIn_iteration`: `DichotomyIn M[G]`.
- `consistentWithZFC_of_inputs`: topology-by-example's `ConsistentWithZFC` for the dichotomy
  with Mathlib's `dimH`. Its only hypothesis is the remaining inputs, for every such `M[G]`:
  Ren–Wang inside `M[G]` and `TailInputs` at every stage.
  The model of CH is `exists_ctm_ch_constructible` and the generic filter is `exists_generic`.
- `consistentWithZFC_of_renWang`: the same, with Ren–Wang in every countable transitive model.
- `consistentWithZFC_of_parts`: the same, with the coding `codingIn` of the stages: its
  hypotheses are Ren–Wang and WP5's `TableLemmaIn (codingIn N)` in every countable transitive
  model, and WP2's `TailGeneric` at the stages.

Search record: glue between our modules and WP2's (`IterandReflect`, `IterandSlalom`);
topology-by-example's `exists_ctm_ch_constructible`, `exists_generic`, `upTo_subset`.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing FilterMiller ProperIteration ForcingToolkit.CTM Erdos1154 E1154

variable {M : CTM.{u}} {G : Set ZFSet.{u}}

/-- The stage indices: the ordinals `α < ω₂` of the ground model. -/
abbrev Stage (M : CTM.{u}) : Type (u + 1) := {α : ZFSet.{u} // α ∈ aleph2In M.carrier}

/-- The model of the stage `α`. -/
noncomputable abbrev stageModel
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M) :
    CTM.{u} :=
  M.extend _ (generic_upTo hG θ.2)

/-- The generic filter of the iterand at the coordinate `α`, tied to `G` (WP2's
`iterSpec_exists_coord`): its branch lies in the tree of every condition of `G` at `α`. -/
noncomputable def stageGeneric
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M) :
    Set ZFSet.{u} :=
  (iterSpec_exists_coord hG θ.2).choose

theorem stageGeneric_spec
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M) :
    ∃ hH : IsGeneric (iterPoset (M.extend _ (generic_upTo hG θ.2)).carrier) (stageGeneric hG θ),
      ((M.extend _ (generic_upTo hG θ.2)).extend _ hH).carrier ⊆ (M.extend _ hG).carrier ∧
      IsSlalom (genSlalom (M.extend _ (generic_upTo hG θ.2)) (stageGeneric hG θ)) ∧
      SlalomIn (M.extend _ hG).carrier
        (genSlalom (M.extend _ (generic_upTo hG θ.2)) (stageGeneric hG θ)) ∧
      ∀ p ∈ G, θ.1 ∈ dom p →
        val (upTo (S := iterSpec M) θ.1 G) (apply p θ.1) ∈ stageGeneric hG θ ∧
        genNodes (M.extend _ (generic_upTo hG θ.2)) (stageGeneric hG θ) ⊆
          rd (List ℕ) (val (upTo (S := iterSpec M) θ.1 G) (apply p θ.1)) :=
  (iterSpec_exists_coord hG θ.2).choose_spec

/-- The generic slalom added at the coordinate `α`. -/
noncomputable def stageSlalom
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M) :
    ℕ → Finset ℕ :=
  genSlalom (stageModel hG θ) (stageGeneric hG θ)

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
  (stageGeneric_spec hG θ).choose_spec.2.1

theorem iterStages_slalomIn
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M) :
    SlalomIn (M.extend _ hG).carrier ((iterStages hG).slalom θ) :=
  (stageGeneric_spec hG θ).choose_spec.2.2.1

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
    (hT : TailInputs hG θ) : (iterStages hG).Trap θ := by
  obtain ⟨K, hKp, hK1, hK2, hTL, hgen⟩ := hT
  exact trap_of_trapAt (iterStages hG) θ K hK1 hK2 hKp
    (trapAt_of K _ _ hTL (shearClosed_of_model (N := (stageModel hG θ).carrier) K hKp hK2)
      hgen fun _ hx => realsIn_sub_floor hx)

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
      RenWangIn (M.extend _ hG).carrier ∧ ∀ θ : Stage M, TailInputs hG θ) :
    ConsistentWithZFC DimDichotomy :=
  consistentWithZFC_of (by
    obtain ⟨M, hCH⟩ := exists_ctm_ch_constructible.{0}
    obtain ⟨G, hG, -⟩ := exists_generic M (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _))
      (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)).one_mem_P
    obtain ⟨hrw, hT⟩ := h M hCH G hG
    exact ⟨M.extend _ hG, dichotomyIn_iteration hCH hG hrw fun θ => iterStages_trap hG θ (hT θ)⟩)

/-- **The consistency certificate**, with Ren–Wang relativised to every countable transitive
model (it is a ZFC theorem, so it holds there; `renWangIn_univ_iff`: in the universe it is
`PlanarEstimate`) and the forcing inputs of Proposition `tail` at the stages. -/
noncomputable def consistentWithZFC_of_renWang (hRW : ∀ N : CTM.{0}, RenWangIn N.carrier)
    (hT : ∀ (M : CTM.{0}), CHIn M.carrier → ∀ (G : Set ZFSet.{0})
      (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M),
      TailInputs hG θ) :
    ConsistentWithZFC DimDichotomy :=
  consistentWithZFC_of_inputs fun M hCH G hG => ⟨hRW _, hT M hCH G hG⟩

/-- `TailInputs` with the coding `codingIn` of the stage model. -/
theorem tailInputs_of_codingIn
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M)
    (hTL : TableLemmaIn (codingIn (stageModel hG θ).carrier))
    (hgen : ∀ x ∈ RealsIn (M.extend _ hG).carrier, 0 ≤ x → x < 1 → x ∉ Zset (stageSlalom hG θ) →
      ∀ (Y : Set (ℝ × ℝ)) (C : ℝ) (c : LineCode), Set2In (stageModel hG θ).carrier Y →
        LineCodeIn (stageModel hG θ).carrier c → 0 < C → Y ⊆ box C →
        TailGeneric (codingIn (stageModel hG θ).carrier) x Y C c) :
    TailInputs hG θ :=
  ⟨codingIn _, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, hTL, hgen⟩

/-- **The consistency certificate from its three parts**: Ren–Wang in every countable
transitive model, WP5's table lemma in every countable transitive model (for `codingIn`), and
WP2's genericity statement `TailGeneric` at the stages of the iteration. -/
noncomputable def consistentWithZFC_of_parts (hRW : ∀ N : CTM.{0}, RenWangIn N.carrier)
    (hTL : ∀ N : CTM.{0}, TableLemmaIn (codingIn N.carrier))
    (hgen : ∀ (M : CTM.{0}), CHIn M.carrier → ∀ (G : Set ZFSet.{0})
      (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M),
      ∀ x ∈ RealsIn (M.extend _ hG).carrier, 0 ≤ x → x < 1 → x ∉ Zset (stageSlalom hG θ) →
      ∀ (Y : Set (ℝ × ℝ)) (C : ℝ) (c : LineCode), Set2In (stageModel hG θ).carrier Y →
        LineCodeIn (stageModel hG θ).carrier c → 0 < C → Y ⊆ box C →
        TailGeneric (codingIn (stageModel hG θ).carrier) x Y C c) :
    ConsistentWithZFC DimDichotomy :=
  consistentWithZFC_of_renWang hRW fun M hCH G hG θ =>
    tailInputs_of_codingIn hG θ (hTL _) (hgen M hCH G hG θ)

end E1154.CTM.Iterand
