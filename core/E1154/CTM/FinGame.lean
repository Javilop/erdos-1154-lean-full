import Mathlib

/-!
# Finite games and finite certificates for their values (WP5)

A finite game is given on an arbitrary type `β` of states. A state is either final (`done`), where
the value is given by `leaf`, or it offers a finite family `opts b` of options; then `step b φ`
gives the value when `φ S` is the value after the option `S`. A rank decreases along every move, so
the value `win b` is defined by backward induction.

The value is characterised by a finite certificate: a set `L` of states that is *correct* on a
family of positions closed under the moves (`(b ∈ L ↔ node b L)` for each position `b`). Correct
sets agree with `win` on the positions, and the positions where Avoid wins form a correct set,
which is finite when the positions are. So `win b₀ ↔ ∃ L finite, L correct, b₀ ∈ L`. This is the
form in which the value of the game of §4.2 becomes definable over a transitive model: the
quantifier over `L` ranges over finite sets, and correctness is one universally quantified
condition with no recursion (`Definable/Game.lean`).

Search record (25 Dec 2026), before writing:
- Mathlib (`fc4f59e`, `d747d52`): `SetTheory.PGame`/`IGame` are combinatorial games without
  certificates; nothing under `Computability` evaluates finite games.
- DRMacIver/topology-by-example@bc1c08a: finite games appear inside fusion proofs
  (`FiniteNorm`, `QSetIteration`), with no reusable certificate lemma (grep `Correct`,
  `labelling`, `backward induction`).
- `gh search code` (Lean): "backward induction finite game", "winning labelling unique",
  "avoidWin": no reusable statement.
The lemma is generic, so it is meant to move to `Javilop/lean-forcing-toolkit` (`ForcingToolkit/CTM`)
once that package depends on topology-by-example.
-/

namespace E1154.CTM

universe u v

/-- A finite game on states `β` with options in `O`. -/
structure FinGame (β : Type u) (O : Type v) where
  /-- Final states. -/
  done : β → Prop
  /-- The value at a final state. -/
  leaf : β → Prop
  /-- The options offered at a state. -/
  opts : β → Finset O
  /-- The state after an option. -/
  ext : β → O → β
  /-- The value at a state, given the values after the options. -/
  step : β → (O → Prop) → Prop
  /-- A rank that decreases along every move. -/
  rank : β → ℕ
  rank_ext : ∀ b S, ¬ done b → rank (ext b S) < rank b
  /-- `step` only looks at the offered options. -/
  step_congr : ∀ b (φ ψ : O → Prop), (∀ S ∈ opts b, (φ S ↔ ψ S)) → (step b φ ↔ step b ψ)

namespace FinGame

open Classical in
attribute [local instance] Classical.propDecidable

variable {β : Type u} {O : Type v} (g : FinGame β O)

/-- The value of the game at a state. -/
def win (b : β) : Prop :=
  if h : g.done b then g.leaf b else g.step b (fun S => win (g.ext b S))
termination_by g.rank b
decreasing_by exact g.rank_ext b S h

theorem win_done {b : β} (h : g.done b) : g.win b ↔ g.leaf b := by
  rw [win, dif_pos h]

theorem win_step {b : β} (h : ¬ g.done b) : g.win b ↔ g.step b (fun S => g.win (g.ext b S)) := by
  rw [win, dif_neg h]

/-- The condition a correct set must satisfy at a state. -/
def node (L : Set β) (b : β) : Prop :=
  if g.done b then g.leaf b else g.step b (fun S => g.ext b S ∈ L)

/-- `L` is correct on the positions `Pos`. -/
def Correct (Pos : β → Prop) (L : Set β) : Prop := ∀ b, Pos b → (b ∈ L ↔ g.node L b)

/-- A family of positions is closed if it is closed under the offered moves. -/
def Closed (Pos : β → Prop) : Prop := ∀ b S, Pos b → ¬ g.done b → S ∈ g.opts b → Pos (g.ext b S)

/-- A correct set agrees with the value on the positions. -/
theorem mem_iff_win_of_correct {Pos : β → Prop} (hPos : g.Closed Pos) {L : Set β}
    (hL : g.Correct Pos L) : ∀ b, Pos b → (b ∈ L ↔ g.win b) := by
  intro b
  induction h : g.rank b using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    intro hb
    rw [hL b hb, node]
    by_cases hd : g.done b
    · rw [if_pos hd, g.win_done hd]
    · rw [if_neg hd, g.win_step hd]
      apply g.step_congr
      intro S hS
      exact ih _ (h ▸ g.rank_ext b S hd) _ rfl (hPos b S hb hd hS)

/-- The positions where Avoid wins form a correct set. -/
theorem correct_win (Pos : β → Prop) (hPos : g.Closed Pos) :
    g.Correct Pos {b | Pos b ∧ g.win b} := by
  intro b hb
  simp only [Set.mem_setOf_eq, hb, true_and, node]
  by_cases hd : g.done b
  · rw [if_pos hd, g.win_done hd]
  · rw [if_neg hd, g.win_step hd]
    apply g.step_congr
    intro S hS
    simp [hPos b S hb hd hS]

/-- **Certificates.** On a finite closed family of positions, the value at a position is given by
the existence of a finite correct set containing it. -/
theorem win_iff_exists_correct {Pos : β → Prop} (hPos : g.Closed Pos)
    (hfin : {b | Pos b}.Finite) {b₀ : β} (hb₀ : Pos b₀) :
    g.win b₀ ↔ ∃ L : Set β, L.Finite ∧ g.Correct Pos L ∧ b₀ ∈ L := by
  constructor
  · intro h
    exact ⟨{b | Pos b ∧ g.win b}, hfin.subset fun b hb => hb.1, g.correct_win Pos hPos,
      hb₀, h⟩
  · rintro ⟨L, -, hL, hb⟩
    exact (g.mem_iff_win_of_correct hPos hL b₀ hb₀).mp hb

/-- The same with the universal quantifier: every correct set decides the value. -/
theorem win_iff_forall_correct {Pos : β → Prop} (hPos : g.Closed Pos) {b₀ : β} (hb₀ : Pos b₀) :
    g.win b₀ ↔ ∀ L : Set β, g.Correct Pos L → b₀ ∈ L :=
  ⟨fun h L hL => (g.mem_iff_win_of_correct hPos hL b₀ hb₀).mpr h,
    fun h => (h _ (g.correct_win Pos hPos)).2⟩

/-! ## The states reachable from a start -/

/-- The states reachable from `b₀` by offered moves. -/
inductive Reach (b₀ : β) : β → Prop
  | start : Reach b₀ b₀
  | ext {b : β} {S : O} : Reach b₀ b → ¬ g.done b → S ∈ g.opts b → Reach b₀ (g.ext b S)

theorem closed_reach (b₀ : β) : g.Closed (g.Reach b₀) :=
  fun _ _ hb hd hS => Reach.ext hb hd hS

theorem reach_rank {b₀ b : β} (hb : g.Reach b₀ b) : b = b₀ ∨ g.rank b < g.rank b₀ := by
  induction hb with
  | start => exact Or.inl rfl
  | @ext b S _ hd _ ih =>
    right
    rcases ih with rfl | h
    · exact g.rank_ext _ S hd
    · exact (g.rank_ext b S hd).trans h

/-- Finitely many states are reachable. -/
theorem reach_finite (b₀ : β) : {b | g.Reach b₀ b}.Finite := by
  have key : ∀ n, {b | g.Reach b₀ b ∧ g.rank b₀ - n ≤ g.rank b}.Finite := by
    intro n
    induction n with
    | zero =>
      refine (Set.finite_singleton b₀).subset ?_
      rintro b ⟨hb, hr⟩
      rcases g.reach_rank hb with rfl | h
      · rfl
      · omega
    | succ n ih =>
      refine ((Set.finite_singleton b₀).union (ih.biUnion fun b _ =>
        ((g.opts b).finite_toSet.image (g.ext b)))).subset ?_
      rintro b ⟨hb, hr⟩
      cases hb with
      | start => exact Or.inl rfl
      | @ext b' S hb' hd hS =>
        right
        have := g.rank_ext b' S hd
        exact Set.mem_biUnion (x := b') ⟨hb', by omega⟩ ⟨S, hS, rfl⟩
  refine (key (g.rank b₀)).subset ?_
  intro b hb
  exact ⟨hb, by omega⟩

/-- **Certificates on the reachable states.** -/
theorem win_iff_exists_correct_reach (b₀ : β) :
    g.win b₀ ↔ ∃ L : Set β, L.Finite ∧ g.Correct (g.Reach b₀) L ∧ b₀ ∈ L :=
  g.win_iff_exists_correct (g.closed_reach b₀) (g.reach_finite b₀) Reach.start

/-! ## Simulation -/

/-- Two games related by a map of states that respects the rules have the same values. -/
theorem win_map {β' : Type*} (g' : FinGame β' O) (e : β' → β)
    (hdone : ∀ b, g'.done b ↔ g.done (e b)) (hleaf : ∀ b, g'.done b → (g'.leaf b ↔ g.leaf (e b)))
    (hopts : ∀ b, ¬ g'.done b → g'.opts b = g.opts (e b))
    (hext : ∀ b S, ¬ g'.done b → S ∈ g'.opts b → e (g'.ext b S) = g.ext (e b) S)
    (hstep : ∀ b φ, ¬ g'.done b → (g'.step b φ ↔ g.step (e b) φ)) :
    ∀ b, g'.win b ↔ g.win (e b) := by
  intro b
  induction h : g'.rank b using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    by_cases hd : g'.done b
    · rw [g'.win_done hd, g.win_done ((hdone b).mp hd), hleaf b hd]
    · have hd' : ¬ g.done (e b) := fun h' => hd ((hdone b).mpr h')
      rw [g'.win_step hd, g.win_step hd', hstep b _ hd]
      apply g.step_congr
      intro S hS
      rw [← hopts b hd] at hS
      rw [← hext b S hd hS]
      exact ih _ (h ▸ g'.rank_ext b S hd) _ rfl

/-- Simulation on a family of good states closed under the moves of `g'`. -/
theorem win_map_on {β' : Type*} (g' : FinGame β' O) (e : β' → β) (Good : β' → Prop)
    (hGood : ∀ b S, Good b → ¬ g'.done b → S ∈ g'.opts b → Good (g'.ext b S))
    (hdone : ∀ b, Good b → (g'.done b ↔ g.done (e b)))
    (hleaf : ∀ b, Good b → g'.done b → (g'.leaf b ↔ g.leaf (e b)))
    (hopts : ∀ b, Good b → ¬ g'.done b → g'.opts b = g.opts (e b))
    (hext : ∀ b S, Good b → ¬ g'.done b → S ∈ g'.opts b → e (g'.ext b S) = g.ext (e b) S)
    (hstep : ∀ b φ, Good b → ¬ g'.done b → (g'.step b φ ↔ g.step (e b) φ)) :
    ∀ b, Good b → (g'.win b ↔ g.win (e b)) := by
  intro b
  induction h : g'.rank b using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    intro hb
    by_cases hd : g'.done b
    · rw [g'.win_done hd, g.win_done ((hdone b hb).mp hd), hleaf b hb hd]
    · have hd' : ¬ g.done (e b) := fun h' => hd ((hdone b hb).mpr h')
      rw [g'.win_step hd, g.win_step hd', hstep b _ hb hd]
      apply g.step_congr
      intro S hS
      rw [← hopts b hb hd] at hS
      rw [← hext b S hb hd hS]
      exact ih _ (h ▸ g'.rank_ext b S hd) _ rfl (hGood b S hb hd hS)

/-- Reachable states are the ends of finite chains of offered moves. -/
theorem reach_iff_chain (b₀ b : β) : g.Reach b₀ b ↔ ∃ (ss : List β) (os : List O),
    ss.length = os.length + 1 ∧ ss[0]? = some b₀ ∧ ss[os.length]? = some b ∧
    ∀ i < os.length, ∃ c c' S, ss[i]? = some c ∧ os[i]? = some S ∧ ss[i + 1]? = some c' ∧
      ¬ g.done c ∧ S ∈ g.opts c ∧ g.ext c S = c' := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨[b₀], [], rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | @ext c S _ hd hS ih =>
      obtain ⟨ss, os, hlen, h0, hlast, hchain⟩ := ih
      refine ⟨ss ++ [g.ext c S], os ++ [S], by simp [hlen], ?_, ?_, ?_⟩
      · rw [List.getElem?_append_left (by omega)]; exact h0
      · rw [List.getElem?_append_right (by simp; omega)]; simp [hlen]
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · obtain ⟨d, d', T, h1, h2, h3, h4⟩ := hchain i hi
          refine ⟨d, d', T, ?_, ?_, ?_, h4⟩
          · rw [List.getElem?_append_left (by omega)]; exact h1
          · rw [List.getElem?_append_left (by omega)]; exact h2
          · rw [List.getElem?_append_left (by omega)]; exact h3
        · refine ⟨c, g.ext c S, S, ?_, ?_, ?_, hd, hS, rfl⟩
          · rw [List.getElem?_append_left (by omega)]; exact hlast
          · rw [List.getElem?_append_right (le_refl _)]; simp
          · rw [List.getElem?_append_right (by omega)]; simp [hlen]
  · rintro ⟨ss, os, hlen, h0, hlast, hchain⟩
    suffices key : ∀ i ≤ os.length, ∀ c, ss[i]? = some c → g.Reach b₀ c from
      key _ le_rfl b hlast
    intro i
    induction i with
    | zero => intro _ c hc; rw [h0] at hc; cases hc; exact Reach.start
    | succ i ih =>
      intro hi c hc
      obtain ⟨d, d', T, h1, h2, h3, h4, h5, h6⟩ := hchain i (by omega)
      rw [hc] at h3; cases h3
      rw [← h6]
      exact Reach.ext (ih (by omega) d h1) h4 h5

end FinGame

end E1154.CTM
