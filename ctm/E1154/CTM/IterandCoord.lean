import E1154.CTM.IterandSlalom
import E1154.CTM.IterandTreeIter

/-!
# The generic filter at one coordinate of the iteration (WP2, for `TailGeneric`)

At a coordinate `α < ω₂` of the paper's iteration, the final model contains an
`N_α`-generic filter `H` for the tree forcing `iterPoset N_α` (`ProperIteration.exists_step`).
topology-by-example's successor split (`CSIterSucc.Stage.split`) also says that `H` contains the
value at `G_α` of the `α`-th entry of every condition of the generic filter at stage `α + 1`; the
statement of `exists_step` drops this. Here it is kept, and lifted to the full generic filter:

* `exists_step_coord`: `H` contains `val G_α (p α)` for every `p ∈ G` with `α ∈ dom p`;
* `iterSpec_exists_coord`: for the paper's iteration, the generic slalom `genSlalom N_α H` is a
  slalom of the final model, and the generic branch at `α` lies in the tree `val G_α (p α)` of
  every condition `p ∈ G` with `α` in its support. This is what "the generic path is legal in the
  tables of `q ∈ G`" rests on.

## Search record (25 Dec 2026)

Reused: topology-by-example's `CSIterSucc.Stage.split` (its last conjunct), the proof of
`ProperIteration.exists_step` (six lines, adapted to keep that conjunct), `csIterP_restrict_mem`,
`csIter_le_restrict_self`, `apply_restrict`, `dom_restrict`, `generic_upTo`, `upTo_subset`; our
`iterSpec_eval`, `genSlalom_isSlalom`, `genSlalom_slalomIn`, `mem_rd_genBranch`. Nothing in
topology-by-example states the coordinate property for the full generic filter.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TransitiveModel FilterMiller ProperIteration

variable {M : CTM.{u}} {S : CSIterSpec M (aleph2In M.carrier)} {G : Set ZFSet.{u}}

/-- Every condition of the generic filter with `α` in its support restricts to a condition of the
generic filter at stage `α + 1` with the same `α`-th entry. -/
theorem restrict_mem_upTo_succ (hG : IsGeneric (csIterPoset M S (ZFSet.mem_insert _ _)) G)
    {α : ZFSet.{u}} (hα : α ∈ aleph2In M.carrier) {p : ZFSet.{u}} (hpG : p ∈ G)
    (hpα : α ∈ dom p) :
    restrict p (insert α α) ∈ upTo (S := S) (insert α α) G ∧
      α ∈ dom (restrict p (insert α α)) ∧ apply (restrict p (insert α α)) α = apply p α := by
  have hs : insert α α ∈ aleph2In M.carrier := isLimitOrdinal_aleph2In.2.2 _ hα
  have hi := ZFSet.mem_insert_of_mem (aleph2In M.carrier) hs
  have hk := ZFSet.mem_insert (aleph2In M.carrier) (aleph2In M.carrier)
  have hp : p ∈ (csIterPoset M S hk).P := hG.subset hpG
  have hsub : insert α α ⊆ aleph2In M.carrier := fun x hx ↦ by
    rcases ZFSet.mem_insert_iff.mp hx with rfl | hx
    · exact hα
    · exact isOrdinal_aleph2In.isTransitive _ hα hx
  have hle := csIter_le_restrict_self S hi hk hsub hp
  have hrG : restrict p (insert α α) ∈ G := hG.upward hpG hle.mem_right hle
  have hrP : restrict p (insert α α) ∈ csIterP M S (insert α α) :=
    csIterP_restrict_mem S (csIter_isOrdinal S hi) (csIter_mem_M S hi) (csIter_mem_M S hk) hp
  have hfun : IsFunction p := ((mem_csIterP S hk).mp hp).2.1
  refine ⟨⟨hrP, hrG⟩, ?_, apply_restrict hfun hpα (ZFSet.mem_insert α α)⟩
  rw [dom_restrict]
  exact ZFSet.mem_inter.mpr ⟨hpα, ZFSet.mem_insert α α⟩

/-- **The generic filter at a coordinate.** The final model contains an `N_α`-generic filter `H`
for the iterand at `α`, which contains the value at `G_α` of the `α`-th entry of every condition
of the generic filter with `α` in its support. -/
theorem exists_step_coord (hG : IsGeneric (csIterPoset M S (ZFSet.mem_insert _ _)) G)
    {α : ZFSet.{u}} (hα : α ∈ aleph2In M.carrier) :
    ∃ H, ∃ hH : IsGeneric ((csIterStageQ M S hα).eval (generic_upTo hG hα)) H,
      ((M.extend _ (generic_upTo hG hα)).extend _ hH).carrier ⊆ (M.extend _ hG).carrier ∧
      ∀ p ∈ G, α ∈ dom p → val (upTo (S := S) α G) (apply p α) ∈ H := by
  have hs : insert α α ∈ aleph2In M.carrier := isLimitOrdinal_aleph2In.2.2 _ hα
  have hi := ZFSet.mem_insert_of_mem (aleph2In M.carrier) hs
  let s : CSIterSucc.Stage := ⟨M, _, S, α, hα, hi, _, generic_upTo hG hs⟩
  have hk : s.K = upTo (S := S) α G := by
    refine Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ?_, h.2⟩⟩
    exact csIterP_mono S s.index_mem (csIter_mem_M S hi) s.lo_subset h.1
  obtain ⟨H, hH, h, hc⟩ := s.split (generic_upTo hG hα) hk rfl
  refine ⟨H, hH, h ▸ upTo_subset hG hs, fun p hpG hpα ↦ ?_⟩
  obtain ⟨hr, hrα, hra⟩ := restrict_mem_upTo_succ (S := S) hG hα hpG hpα
  have := hc _ hr hrα
  rwa [hra] at this

/-- **The generic branch at a coordinate of the paper's iteration.** At every `α < ω₂` there is
an `N_α`-generic filter `H` for `iterPoset N_α` in the final model whose generic slalom is a
slalom of the final model, and whose generic branch lies in the tree `val G_α (p α)` of every
condition `p ∈ G` with `α` in its support. -/
theorem iterSpec_exists_coord
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) {α : ZFSet.{u}}
    (hα : α ∈ aleph2In M.carrier) :
    ∃ H, ∃ hH : IsGeneric (iterPoset (M.extend _ (generic_upTo hG hα)).carrier) H,
      ((M.extend _ (generic_upTo hG hα)).extend _ hH).carrier ⊆ (M.extend _ hG).carrier ∧
      IsSlalom (genSlalom (M.extend _ (generic_upTo hG hα)) H) ∧
      SlalomIn (M.extend _ hG).carrier (genSlalom (M.extend _ (generic_upTo hG hα)) H) ∧
      ∀ p ∈ G, α ∈ dom p → val (upTo (S := iterSpec M) α G) (apply p α) ∈ H ∧
        genNodes (M.extend _ (generic_upTo hG hα)) H ⊆
          rd (List ℕ) (val (upTo (S := iterSpec M) α G) (apply p α)) := by
  obtain ⟨H, hH, hsub, hc⟩ := exists_step_coord hG hα
  have key : ∀ Q : ForcingPoset (M.extend _ (generic_upTo hG hα)).carrier,
      Q = iterPoset (M.extend _ (generic_upTo hG hα)).carrier → ∀ hQ : IsGeneric Q H,
      ((M.extend _ (generic_upTo hG hα)).extend Q hQ).carrier ⊆ (M.extend _ hG).carrier →
      ∃ H, ∃ hH : IsGeneric (iterPoset (M.extend _ (generic_upTo hG hα)).carrier) H,
        ((M.extend _ (generic_upTo hG hα)).extend _ hH).carrier ⊆ (M.extend _ hG).carrier ∧
        IsSlalom (genSlalom (M.extend _ (generic_upTo hG hα)) H) ∧
        SlalomIn (M.extend _ hG).carrier (genSlalom (M.extend _ (generic_upTo hG hα)) H) ∧
        ∀ p ∈ G, α ∈ dom p → val (upTo (S := iterSpec M) α G) (apply p α) ∈ H ∧
          genNodes (M.extend _ (generic_upTo hG hα)) H ⊆
            rd (List ℕ) (val (upTo (S := iterSpec M) α G) (apply p α)) := by
    rintro Q rfl hQ hs
    refine ⟨H, hQ, hs, genSlalom_isSlalom hQ, hs (genSlalom_slalomIn hQ), fun p hpG hpα ↦
      ⟨hc p hpG hpα, fun w hw ↦ ?_⟩⟩
    exact ((mem_rd_genBranch hQ.subset w).mp hw) _ (hc p hpG hpα)
  exact key _ (iterSpec_eval M hα (generic_upTo hG hα)) hH hsub

end E1154.CTM.Iterand
