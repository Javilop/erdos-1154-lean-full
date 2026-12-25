import E1154.CTM.FinGame
import E1154.CTM.Arith

/-!
# Values of arithmetical families of finite games are arithmetical (WP5)

A family of finite games `g O`, indexed by oracle families, whose states and options are coded
by natural numbers, has arithmetical components when being final, the value at a final state,
the offered options, the move map and the local step rule (with the continuation values given by
a finite list of states) are arithmetical uniformly in the oracles. Then reachability and the
value of the game are arithmetical, through the finite certificates of `FinGame`:
`win b₀ ↔ ∃ L, L is correct on the states reachable from b₀ ∧ b₀ ∈ L`.

Search record: see `FinGame.lean` and `Arith.lean`; nothing in Mathlib or topology-by-example
evaluates finite games arithmetically.
-/

namespace E1154.CTM

open Encodable

variable {β O : Type*} [Primcodable β] [Primcodable O]

/-- The components of a family of finite games are arithmetical, uniformly in the oracles. -/
structure ArithGame (g : Oracle → FinGame β O) : Prop where
  done : ArithOn fun Or b => (g Or).done b
  leaf : ArithOn fun Or b => (g Or).leaf b
  opts : ArithOn fun Or (p : β × O) => p.2 ∈ (g Or).opts p.1
  ext : ArithOn fun Or (p : β × O × β) => (g Or).ext p.1 p.2.1 = p.2.2
  step : ArithOn fun Or (p : β × List β) => (g Or).step p.1 (fun S => (g Or).ext p.1 S ∈ p.2)

namespace ArithGame

variable {α : Type*} [Primcodable α] {g : Oracle → FinGame β O} (h : ArithGame g)
include h

theorem done' {f : α → β} (hf : Primrec f) : ArithOn fun Or a => (g Or).done (f a) :=
  h.done.comp hf

theorem leaf' {f : α → β} (hf : Primrec f) : ArithOn fun Or a => (g Or).leaf (f a) :=
  h.leaf.comp hf

theorem opts' {f : α → β} {s : α → O} (hf : Primrec f) (hs : Primrec s) :
    ArithOn fun Or a => s a ∈ (g Or).opts (f a) :=
  h.opts.comp (Primrec.pair hf hs)

theorem ext' {f : α → β} {s : α → O} {c : α → β} (hf : Primrec f) (hs : Primrec s)
    (hc : Primrec c) : ArithOn fun Or a => (g Or).ext (f a) (s a) = c a :=
  h.ext.comp (Primrec.pair hf (Primrec.pair hs hc))

theorem step' {f : α → β} {L : α → List β} (hf : Primrec f) (hL : Primrec L) :
    ArithOn fun Or a => (g Or).step (f a) (fun S => (g Or).ext (f a) S ∈ L a) :=
  h.step.comp (Primrec.pair hf hL)

/-- Reachability is arithmetical. -/
theorem reach : ArithOn fun Or (p : β × β) => (g Or).Reach p.1 p.2 := by
  have : ArithOn fun Or (p : β × β) => ∃ (ss : List β) (os : List O),
      ss.length = os.length + 1 ∧ ss[0]? = some p.1 ∧ ss[os.length]? = some p.2 ∧
      ∀ i < os.length, ∃ c c' S, ss[i]? = some c ∧ os[i]? = some S ∧ ss[i + 1]? = some c' ∧
        ¬ (g Or).done c ∧ S ∈ (g Or).opts c ∧ (g Or).ext c S = c' := by
    refine ArithOn.ex (ArithOn.ex ?_)
    arith [h.done', h.opts', h.ext']
  exact this.of_iff fun Or p => ((g Or).reach_iff_chain p.1 p.2).symm

theorem reach' {f c : α → β} (hf : Primrec f) (hc : Primrec c) :
    ArithOn fun Or a => (g Or).Reach (f a) (c a) :=
  h.reach.comp (Primrec.pair hf hc)

/-- **The value of the game is arithmetical.** -/
theorem win : ArithOn fun Or b => (g Or).win b := by
  have : ArithOn fun Or (b₀ : β) => ∃ L : List β,
      (∀ b, (g Or).Reach b₀ b → (b ∈ L ↔ ((g Or).done b ∧ (g Or).leaf b) ∨
        (¬ (g Or).done b ∧ (g Or).step b (fun S => (g Or).ext b S ∈ L)))) ∧ b₀ ∈ L := by
    refine ArithOn.ex ?_
    arith [h.done', h.leaf', h.step', h.reach']
  refine this.of_iff fun Or b₀ => ?_
  rw [(g Or).win_iff_exists_correct_reach b₀]
  have node_iff : ∀ (L : Set β) b, (g Or).node L b ↔ ((g Or).done b ∧ (g Or).leaf b) ∨
      (¬ (g Or).done b ∧ (g Or).step b (fun S => (g Or).ext b S ∈ L)) := by
    intro L b
    unfold FinGame.node
    by_cases hd : (g Or).done b <;> simp [hd]
  constructor
  · rintro ⟨L, hL, hb⟩
    refine ⟨{x | x ∈ L}, L.finite_toSet, ?_, hb⟩
    intro b hb'
    rw [node_iff]
    exact hL b hb'
  · rintro ⟨L, hfin, hL, hb⟩
    obtain ⟨s, rfl⟩ := hfin.exists_finset_coe
    refine ⟨s.toList, ?_, by simpa using hb⟩
    intro b hb'
    have e : {x | x ∈ s.toList} = (s : Set β) := by ext; simp
    have := (hL b hb').trans (node_iff _ b)
    simpa [e] using this

theorem win' {f : α → β} (hf : Primrec f) : ArithOn fun Or a => (g Or).win (f a) :=
  h.win.comp hf

end ArithGame

end E1154.CTM
