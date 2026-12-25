import E1154.CTM.FinalIteration
import E1154.CTM.Definable.TableLemmaIn

/-!
# The consistency certificate with WP5's table lemma (WP3)

`consistentWithZFC_of_parts` (`FinalIteration`) with its table-lemma hypothesis discharged by
WP5's `tableLemmaIn_ctm`. The remaining hypotheses are exactly two: Ren–Wang in every countable
transitive model, and WP2's genericity statement `TailGeneric` at the stages of the iteration.

Search record (26 Dec 2026): glue between `FinalIteration` and WP5's `Definable/TableLemmaIn`;
nothing new beyond the statement.
-/

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing FilterMiller ProperIteration ForcingToolkit.CTM Erdos1154 E1154

/-- **The consistency certificate from Ren–Wang and `TailGeneric`.** -/
noncomputable def consistentWithZFC_of_renWang_tail (hRW : ∀ N : CTM.{0}, RenWangIn N.carrier)
    (hgen : ∀ (M : CTM.{0}), CHIn M.carrier → ∀ (G : Set ZFSet.{0})
      (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) (θ : Stage M),
      ∀ x ∈ RealsIn (M.extend _ hG).carrier, 0 ≤ x → x < 1 → x ∉ Zset (stageSlalom hG θ) →
      ∀ (Y : Set (ℝ × ℝ)) (C : ℝ) (c : LineCode), Set2In (stageModel hG θ).carrier Y →
        LineCodeIn (stageModel hG θ).carrier c → 0 < C → Y ⊆ box C →
        TailGeneric (codingIn (stageModel hG θ).carrier) x Y C c) :
    ConsistentWithZFC DimDichotomy :=
  consistentWithZFC_of_parts hRW tableLemmaIn_ctm hgen

end E1154.CTM.Iterand
