import Mathlib

/-!
# Relations that are arithmetical uniformly in a family of oracle sets (WP5)

`Arith R` says that the relation `R O n` between a family `O : ℕ → Set ℕ` of sets of natural
numbers and a natural number `n` has an arithmetical definition, one formula for all families:
a primitive recursive matrix, membership in the oracles at primitive recursive arguments,
Boolean connectives and quantifiers over `ℕ`. `ArithOn R` is the same for relations on a
`Primcodable` type.

This is the form in which the run of §4 is shown to be definable over a transitive model `N`:
the oracles become reals of `N` (row codes of tables, codes of parameters), and one formula of
set theory defines the relation over `N` for all of them at once
(`ctm/E1154/CTM/Definable/Arith.lean`, by induction on `Arith`). Uniformity is what the
recursion inside `N` needs: the step of the run is one definable relation for all stages.

The lemmas follow the shape of `PartitionTight.Ar` and `PartitionTight.UAr` of
topology-by-example, which are the non-uniform (fixed sets) and the model-dependent versions.

Search record (25 Dec 2026), before writing:
- Mathlib (`fc4f59e`, `d747d52`): `Primrec`, `PrimrecPred`, `RecursiveIn` (oracle
  computability of partial functions); no arithmetical hierarchy relative to oracles.
- DRMacIver/topology-by-example@bc1c08a: `PartitionTight/Arithmetic.lean` (`Ar 𝒩 R`: the codes
  of `R` lie in a fixed family `𝒩` closed under arithmetical operations; not uniform in
  parameters) and `PartitionTight/Uniform.lean` (`UAr V R`: uniform in two sets, but defined
  through a transitive model `V`, so it needs the set-theoretic layer and Lean 4.37).
- `gh search code` (Lean): "arithmetical hierarchy" (FormalizedFormalLogic/Foundation,
  TauCetiProject/TauCeti, LeanPool: syntactic hierarchies of first-order formulas, other
  toolchains, not dependencies of this project), "inductive Arithmetical" (silmaril-lean:
  second-order formulas). None gives a Mathlib-only predicate on relations, uniform in oracles.
The file is generic and Mathlib-only, meant to move to `Javilop/lean-forcing-toolkit`.
-/

namespace E1154.CTM

open Encodable

/-- A family of oracle sets. -/
abbrev Oracle := ℕ → Set ℕ

/-- Relations between an oracle family and a natural number that are arithmetical, uniformly in
the oracles. -/
inductive Arith : (Oracle → ℕ → Prop) → Prop
  | prim {p : ℕ → Prop} : PrimrecPred p → Arith fun _ n => p n
  | mem (i : ℕ) {f : ℕ → ℕ} : Primrec f → Arith fun O n => f n ∈ O i
  | not {R : Oracle → ℕ → Prop} : Arith R → Arith fun O n => ¬ R O n
  | and {R Q : Oracle → ℕ → Prop} : Arith R → Arith Q → Arith fun O n => R O n ∧ Q O n
  | ex {R : Oracle → ℕ → Prop} : Arith R → Arith fun O n => ∃ m, R O (Nat.pair n m)
  | comp {R : Oracle → ℕ → Prop} {f : ℕ → ℕ} : Arith R → Primrec f → Arith fun O n => R O (f n)
  | congr {R Q : Oracle → ℕ → Prop} : Arith R → (∀ O n, R O n ↔ Q O n) → Arith Q

namespace Arith

/-- **Substitution of oracles.** Replacing the oracles by sets that are arithmetical in them,
uniformly, keeps a relation arithmetical. -/
theorem subst {R : Oracle → ℕ → Prop} (h : Arith R) (σ : Oracle → Oracle)
    (hσ : ∀ i, Arith fun O n => n ∈ σ O i) : Arith fun O n => R (σ O) n := by
  induction h with
  | prim hp => exact prim hp
  | mem i hf => exact (hσ i).comp hf
  | not _ ih => exact ih.not
  | and _ _ ih ih' => exact ih.and ih'
  | ex _ ih => exact ih.ex
  | comp _ hf ih => exact ih.comp hf
  | congr _ e ih => exact ih.congr fun O n => e (σ O) n

/-- Renaming the oracles. -/
theorem reindex {R : Oracle → ℕ → Prop} (h : Arith R) (g : ℕ → ℕ) :
    Arith fun O n => R (fun i => O (g i)) n :=
  h.subst (fun O i => O (g i)) fun i => mem (g i) Primrec.id

end Arith

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- A relation on a `Primcodable` type, arithmetical uniformly in the oracles. -/
def ArithOn (R : Oracle → α → Prop) : Prop :=
  Arith fun O n => ∃ a : α, decode n = some a ∧ R O a

namespace ArithOn

variable {R Q : Oracle → α → Prop}

/-- Equivalent relations. -/
theorem of_iff (h : ArithOn R) (e : ∀ O a, R O a ↔ Q O a) : ArithOn Q :=
  Arith.congr h fun O n => by simp only [e]

omit [Primcodable β] [Primcodable γ] in
theorem primrec_isSome (α : Type*) [Primcodable α] :
    PrimrecPred fun n : ℕ => (decode n : Option α).isSome = true :=
  Primrec.eq.comp (Primrec.option_isSome.comp Primrec.decode) (Primrec.const true)

/-- Primitive recursive properties. -/
theorem prim {p : α → Prop} (h : PrimrecPred p) : ArithOn fun _ a => p a := by
  classical
  obtain ⟨_, h⟩ := h
  have hg : Primrec fun n : ℕ => ((decode n : Option α).map fun a => decide (p a)).getD false :=
    Primrec.option_getD.comp (Primrec.option_map Primrec.decode (h.comp Primrec.snd).to₂)
      (Primrec.const false)
  refine Arith.congr (Arith.prim (Primrec.eq.comp hg (Primrec.const true))) fun _ n => ?_
  cases hn : (decode n : Option α) <;> simp

/-- The constant true relation. -/
theorem true_ : ArithOn fun (_ : Oracle) (_ : α) => True :=
  (prim (PrimrecPred.of_eq (p := fun _ : α => (0 : ℕ) = 0)
    (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)) (by simp))).of_iff fun _ _ => Iff.rfl

/-- Membership in an oracle at a primitive recursive argument. -/
theorem mem (i : ℕ) {f : α → ℕ} (hf : Primrec f) : ArithOn fun O a => f a ∈ O i := by
  have hg : Primrec fun n : ℕ => ((decode n : Option α).map f).getD 0 :=
    Primrec.option_getD.comp (Primrec.option_map Primrec.decode (hf.comp Primrec.snd).to₂)
      (Primrec.const 0)
  refine Arith.congr ((Arith.prim (primrec_isSome α)).and (Arith.mem i hg)) fun O n => ?_
  cases hn : (decode n : Option α) <;> simp

/-- Negation. -/
theorem not (h : ArithOn R) : ArithOn fun O a => ¬ R O a := by
  refine Arith.congr ((Arith.prim (primrec_isSome α)).and (Arith.not h)) fun O n => ?_
  cases hn : (decode n : Option α) <;> simp

/-- Conjunction. -/
theorem and (h : ArithOn R) (h' : ArithOn Q) : ArithOn fun O a => R O a ∧ Q O a := by
  refine Arith.congr (Arith.and h h') fun O n => ?_
  cases hn : (decode n : Option α) <;> simp

/-- Disjunction. -/
theorem or (h : ArithOn R) (h' : ArithOn Q) : ArithOn fun O a => R O a ∨ Q O a :=
  (h.not.and h'.not).not.of_iff fun _ _ => by tauto

/-- Implication. -/
theorem imp (h : ArithOn R) (h' : ArithOn Q) : ArithOn fun O a => R O a → Q O a :=
  (h.not.or h').of_iff fun _ _ => by tauto

/-- Equivalence. -/
theorem iff (h : ArithOn R) (h' : ArithOn Q) : ArithOn fun O a => (R O a ↔ Q O a) :=
  ((h.imp h').and (h'.imp h)).of_iff fun _ _ => by tauto

/-- Substitution of a primitive recursive function. -/
theorem comp {P : Oracle → β → Prop} (h : ArithOn P) {f : α → β} (hf : Primrec f) :
    ArithOn fun O a => P O (f a) := by
  have hg : Primrec fun n : ℕ => encode ((decode n : Option α).map f) - 1 :=
    Primrec.nat_sub.comp
      (Primrec.encode.comp (Primrec.option_map Primrec.decode (hf.comp Primrec.snd).to₂))
      (Primrec.const 1)
  refine Arith.congr ((Arith.prim (primrec_isSome α)).and (Arith.comp h hg)) fun O n => ?_
  cases hn : (decode n : Option α) with
  | none => simp
  | some a => simp [encode_some]

/-- Existential quantification. -/
theorem ex {P : Oracle → α → β → Prop} (h : ArithOn fun O (p : α × β) => P O p.1 p.2) :
    ArithOn fun O a => ∃ b, P O a b := by
  refine Arith.congr (Arith.ex h) fun O n => ?_
  simp only [Encodable.decode_prod_val, Nat.unpair_pair]
  constructor
  · rintro ⟨m, ⟨a, b⟩, hd, hab⟩
    cases hn : (decode n : Option α) with
    | none => simp [hn] at hd
    | some a' =>
      cases hm : (decode m : Option β) with
      | none => simp [hn, hm] at hd
      | some b' =>
        simp only [hn, hm, Option.bind_some, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        exact ⟨_, rfl, _, hab⟩
  · rintro ⟨a, ha, b, hb⟩
    exact ⟨encode b, (a, b), by simp [ha], hb⟩

/-- Universal quantification. -/
theorem all {P : Oracle → α → β → Prop} (h : ArithOn fun O (p : α × β) => P O p.1 p.2) :
    ArithOn fun O a => ∀ b, P O a b :=
  (ex (P := fun O a b => ¬ P O a b) h.not).not.of_iff fun _ _ => by simp

/-- Equality of primitive recursive functions. -/
theorem eq {f g : α → β} (hf : Primrec f) (hg : Primrec g) : ArithOn fun _ a => f a = g a :=
  prim (Primrec.eq.comp hf hg)

/-- Order of primitive recursive functions. -/
theorem le {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : ArithOn fun _ a => f a ≤ g a :=
  prim (Primrec.nat_le.comp hf hg)

theorem lt {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : ArithOn fun _ a => f a < g a :=
  prim (Primrec.nat_lt.comp hf hg)

/-- Membership in a list. -/
theorem listMem {f : α → β} {l : α → List β} (hf : Primrec f) (hl : Primrec l) :
    ArithOn fun _ a => f a ∈ l a := by
  classical
  exact (prim ((Primrec.eq (α := β)).exists_mem_list.comp hl hf)).of_iff fun _ _ => by simp

/-- Bounded existential quantification over `ℕ`. -/
theorem bex {P : Oracle → α → ℕ → Prop} {f : α → ℕ} (hf : Primrec f)
    (h : ArithOn fun O (p : α × ℕ) => P O p.1 p.2) : ArithOn fun O a => ∃ m < f a, P O a m :=
  ex ((lt Primrec.snd (hf.comp Primrec.fst)).and h)

/-- Bounded universal quantification over `ℕ`. -/
theorem ball {P : Oracle → α → ℕ → Prop} {f : α → ℕ} (hf : Primrec f)
    (h : ArithOn fun O (p : α × ℕ) => P O p.1 p.2) : ArithOn fun O a => ∀ m < f a, P O a m :=
  all ((lt Primrec.snd (hf.comp Primrec.fst)).imp h)

/-- Relations on `ℕ` in the two forms. -/
theorem toArith {R : Oracle → ℕ → Prop} (h : ArithOn R) : Arith R :=
  Arith.congr h fun O n => by simp

theorem ofArith {R : Oracle → ℕ → Prop} (h : Arith R) : ArithOn R :=
  Arith.congr h fun O n => by simp

/-- Substitution of oracles. -/
theorem subst (h : ArithOn R) (σ : Oracle → Oracle) (hσ : ∀ i, Arith fun O n => n ∈ σ O i) :
    ArithOn fun O a => R (σ O) a :=
  Arith.subst h σ hσ

/-- Substitution of oracles given as arithmetical sets of codes. -/
theorem subst' (h : ArithOn R) (σ : Oracle → Oracle)
    (hσ : ∀ i, ArithOn fun O (n : ℕ) => n ∈ σ O i) : ArithOn fun O a => R (σ O) a :=
  h.subst σ fun i => (hσ i).toArith

end ArithOn

/-- Prove that a relation is arithmetical uniformly in the oracles, or that a function is
primitive recursive, from the shape of the expression. The arguments are known facts of these
kinds. Modelled on `uarith` of topology-by-example (`PartitionTight/Uniform.lean`). -/
syntax "arith" ("[" term,* "]")? : tactic

open Lean in
macro_rules
| `(tactic| arith) => `(tactic| arith [])
| `(tactic| arith [$hs,*]) => do
  let alts ← hs.getElems.mapM fun t => `(tactic| first
    | with_reducible exact $t
    | with_reducible refine $t ?_
    | with_reducible refine $t ?_ ?_
    | with_reducible refine $t ?_ ?_ ?_
    | with_reducible refine $t ?_ ?_ ?_ ?_
    | with_reducible refine $t ?_ ?_ ?_ ?_ ?_
    | with_reducible refine Primrec.comp $t ?_
    | with_reducible refine Primrec₂.comp $t ?_ ?_
    | with_reducible refine ArithOn.comp $t ?_)
  let user ← alts.foldrM (init := ← `(tactic| fail)) fun a b =>
    `(tactic| first | ($a:tactic) | ($b:tactic))
  `(tactic| repeat' ((try beta_reduce); first
    | with_reducible exact Primrec.id
    | with_reducible exact Primrec.fst
    | with_reducible exact Primrec.snd
    | with_reducible exact Primrec.const _
    | ($user:tactic)
    | with_reducible refine Primrec.fst.comp ?_
    | with_reducible refine Primrec.snd.comp ?_
    | with_reducible refine Primrec.pair ?_ ?_
    | with_reducible refine Primrec.option_some.comp ?_
    | with_reducible refine Primrec.option_getD.comp ?_ ?_
    | with_reducible refine Primrec.encode.comp ?_
    | with_reducible refine Primrec.decode.comp ?_
    | with_reducible refine Primrec.list_getElem?.comp ?_ ?_
    | with_reducible refine Primrec.list_append.comp ?_ ?_
    | with_reducible refine Primrec.list_cons.comp ?_ ?_
    | with_reducible refine Primrec.list_length.comp ?_
    | with_reducible refine Primrec.list_drop.comp ?_ ?_
    | with_reducible refine Primrec.list_take.comp ?_ ?_
    | with_reducible refine Primrec.unpair.comp ?_
    | with_reducible refine Primrec.succ.comp ?_
    | with_reducible refine Primrec.nat_add.comp ?_ ?_
    | with_reducible refine Primrec.nat_sub.comp ?_ ?_
    | with_reducible refine Primrec.nat_mul.comp ?_ ?_
    | with_reducible refine Primrec₂.natPair.comp ?_ ?_
    | with_reducible refine ArithOn.true_
    | with_reducible refine ArithOn.and ?_ ?_
    | with_reducible refine ArithOn.or ?_ ?_
    | with_reducible refine ArithOn.not ?_
    | with_reducible refine ArithOn.eq ?_ ?_
    | with_reducible refine ArithOn.le ?_ ?_
    | with_reducible refine ArithOn.lt ?_ ?_
    | with_reducible refine ArithOn.listMem ?_ ?_
    | with_reducible refine ArithOn.bex ?_ ?_
    | with_reducible refine ArithOn.ball ?_ ?_
    | with_reducible refine ArithOn.ex ?_
    | with_reducible refine ArithOn.all ?_
    | with_reducible refine ArithOn.mem _ ?_
    | with_reducible refine ArithOn.iff ?_ ?_
    | with_reducible refine ArithOn.imp ?_ ?_))

section Examples

example : ArithOn fun O (p : ℕ × ℕ) => ∃ m, p.1 + m ∈ O 0 ∧ ∀ k < p.2, k ∉ O 1 := by arith

end Examples

end E1154.CTM
