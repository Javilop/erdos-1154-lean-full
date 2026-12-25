import E1154.CTM.Arith

/-!
# Substitution of oracles that depend on the argument (WP5)

`ArithOn.subst` replaces the oracles by sets arithmetical in them, the same for every argument.
Here the new oracles may also depend on a parameter `b : β` of the argument
(`ArithOn.substP`): if `n ∈ σ O b i` is arithmetical in `(b, n)`, uniformly in `O`, then so is
`R (σ O b) a` in `(b, a)`. This is used to read the list of a group `ℓ` (a parameter) out of
the packed state of the run.

Search record: `Arith.subst` (`Arith.lean`) is the parameter-free case; topology-by-example
`PartitionTight/Uniform.lean` has no parametric substitution. New.
-/

namespace E1154.CTM

open Encodable

namespace Arith

/-- **Parametric substitution of oracles**, on `ℕ`. -/
theorem substP {R : Oracle → ℕ → Prop} (h : Arith R) (σ : Oracle → ℕ → Oracle)
    (hσ : ∀ i, Arith fun O m => (Nat.unpair m).2 ∈ σ O (Nat.unpair m).1 i) :
    ∀ {g f : ℕ → ℕ}, Primrec g → Primrec f → Arith fun O m => R (σ O (g m)) (f m) := by
  induction h with
  | prim hp => intro g f _ hf; exact prim (hp.comp hf)
  | @mem i f₀ hf₀ =>
    intro g f hg hf
    exact ((hσ i).comp (Primrec₂.natPair.comp hg (hf₀.comp hf))).congr fun O m => by simp
  | not _ ih => intro g f hg hf; exact (ih hg hf).not
  | and _ _ ih ih' => intro g f hg hf; exact (ih hg hf).and (ih' hg hf)
  | @ex R₀ _ ih =>
    intro g f hg hf
    have := ih (g := fun m => g (Nat.unpair m).1)
      (f := fun m => Nat.pair (f (Nat.unpair m).1) (Nat.unpair m).2)
      (hg.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec₂.natPair.comp (hf.comp (Primrec.fst.comp Primrec.unpair))
        (Primrec.snd.comp Primrec.unpair))
    exact this.ex.congr fun O m => by simp
  | @comp R₀ f₀ _ hf₀ ih => intro g f hg hf; exact ih hg (hf₀.comp hf)
  | congr _ e ih => intro g f hg hf; exact (ih hg hf).congr fun O m => e _ _

end Arith

namespace ArithOn

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- **Parametric substitution of oracles.** -/
theorem substP {R : Oracle → α → Prop} (h : ArithOn R) (σ : Oracle → β → Oracle)
    (hσ : ∀ i, ArithOn fun O (p : β × ℕ) => p.2 ∈ σ O p.1 i) :
    ArithOn fun O (p : β × α) => R (σ O p.1) p.2 := by
  classical
  let σ' : Oracle → ℕ → Oracle := fun O m i => {n | ∃ b : β, decode m = some b ∧ n ∈ σ O b i}
  have hσ' : ∀ i, Arith fun O m => (Nat.unpair m).2 ∈ σ' O (Nat.unpair m).1 i := by
    intro i
    refine (hσ i).congr fun O m => ?_
    simp only [σ', Set.mem_setOf_eq, decode_prod_val, Encodable.decode_nat, Option.map_some,
      Option.bind_eq_some_iff, Option.some.injEq, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨b, k, ⟨b', hb, rfl, rfl⟩, h⟩; exact ⟨b', hb, h⟩
    · rintro ⟨b, hb, h⟩; exact ⟨b, _, ⟨b, hb, rfl, rfl⟩, h⟩
  have h1 := Arith.substP h σ' hσ' (g := fun m => (Nat.unpair m).1)
    (f := fun m => (Nat.unpair m).2) (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair)
  have h0 : Arith fun _ m => (decode (α := β) (Nat.unpair m).1).isSome :=
    Arith.prim ((primrec_isSome β).comp (Primrec.fst.comp Primrec.unpair))
  refine (h0.and h1).congr fun O n => ?_
  rcases hb : decode (α := β) (Nat.unpair n).1 with _ | b
  · simp [decode_prod_val, hb]
  · have e : σ' O (Nat.unpair n).1 = σ O b := by
      funext i; ext k; simp [σ', hb]
    simp only [e, decode_prod_val, hb, Option.isSome_some, true_and, Option.bind_some,
      Option.map_eq_some_iff, Prod.exists]
    constructor
    · rintro ⟨a, ha, hR⟩; exact ⟨b, a, ⟨a, ha, rfl⟩, hR⟩
    · rintro ⟨b', a, ⟨a', ha, he⟩, hR⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨_, ha, hR⟩

/-- A relation on pairs, read on `ℕ` through `Nat.unpair`. -/
theorem toArith₂ {R : Oracle → ℕ × ℕ → Prop} (h : ArithOn R) :
    Arith fun O n => R O (Nat.unpair n) :=
  Arith.congr h fun O n => by simp [decode_prod_val]

end ArithOn

end E1154.CTM
