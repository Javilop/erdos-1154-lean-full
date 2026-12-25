import Mathlib
import TopologyByExample.Forcing.FiniteNorm.Definable
import E1154.CTM.Arith

/-!
# Uniformly arithmetical relations are definable over every transitive model (WP1, for WP5)

`E1154.CTM.Arith R` (core, Mathlib-only) says that `R O n` has one arithmetical definition for
all oracle families `O : ℕ → Set ℕ`. Over a transitive model `N`, with the oracles read from
members of `N` (`rd ℕ`) and the number from a member of `ω` (`de ℕ`), that definition is a
first-order formula over `N` (`arith_definable`), so the relation at oracles of `N` is a set of
`N` (`arith_real`).

The proof is an induction on `Arith` of a stronger claim (`arith_definable_gen`): for every
renaming `σ` of the oracle variables and every definable number `t`, the relation at the
oracles `rd ℕ (ρ (σ i))` and at `t ρ` is definable. Primitive recursive matrices and arguments
go through topology-by-example's `Term.primrec`; the number quantifier through `ex_coded` and
`Term.natPair`.

**Search record (25 Dec 2026).** topology-by-example@`bc1c08a`: `FiniteNorm.Definable`
(`Term.primrec`), `FilterMiller.Reals` (`ex_coded`, `Term.mem`, `STerm.ofDef`, `STerm.real_of`),
`PartitionTight.Uniform` (`UAr`: uniform in two sets, defined through the model; not this
inductive form). Mathlib: `Primrec.nat_iff`, `Primrec.ite`. `gh search code --language lean`
"arithmetical definable transitive model oracle": nothing.
-/

universe u

namespace ForcingToolkit.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller

variable {N : Set ZFSet.{u}} [TransitiveModel N]

/-- The induction behind `arith_definable`: any renaming of the oracle variables, any definable
number. -/
theorem arith_definable_gen {R : E1154.CTM.Oracle → ℕ → Prop} (h : E1154.CTM.Arith R) :
    ∀ (σ : ℕ → ℕ) {t : (ℕ → ZFSet.{u}) → ℕ}, Term N t →
      DefinablePred N (fun ρ => R (fun i => rd ℕ (ρ (σ i))) (t ρ)) := by
  induction h with
  | @prim p hp =>
    intro σ t ht
    classical
    have hF : Nat.Primrec (fun n => if p n then 1 else 0) :=
      Primrec.nat_iff.mp (Primrec.ite hp (Primrec.const 1) (Primrec.const 0))
    refine ((Term.primrec hF ht).eq (Term.const 1)).of_iff fun ρ _ => ?_
    by_cases hpt : p (t ρ) <;> simp [hpt]
  | @mem i f hf =>
    intro σ t ht
    exact Term.mem (Term.primrec (Primrec.nat_iff.mp hf) ht) (STerm.ofDef (.var (σ i)))
  | not _ ih =>
    intro σ t ht
    exact (ih σ ht).not
  | and _ _ ih ih' =>
    intro σ t ht
    exact (ih σ ht).and (ih' σ ht)
  | @ex R _ ih =>
    intro σ t ht
    exact ex_coded (P := fun m ρ => R (fun i => rd ℕ (ρ (σ i))) (Nat.pair (t ρ) m))
      (ih (fun i => σ i + 1) (Term.natPair ht.shift (Term.ofDef (.var 0))))
  | @comp R f _ hf ih =>
    intro σ t ht
    exact ih σ (Term.primrec (Primrec.nat_iff.mp hf) ht)
  | congr _ e ih =>
    intro σ t ht
    exact (ih σ ht).of_iff fun ρ _ => e _ _

/-- **Uniformly arithmetical relations are definable over every transitive model**: oracle `i`
is read from the variable `i + 1`, the number from the variable `0`. -/
theorem arith_definable {R : E1154.CTM.Oracle → ℕ → Prop} (h : E1154.CTM.Arith R) :
    DefinablePred N fun ρ => R (fun i => rd ℕ (ρ (i + 1))) (de ℕ (ρ 0)) :=
  arith_definable_gen h (fun i => i + 1) (Term.ofDef (.var 0))

/-- A uniformly arithmetical relation at oracles of `N` is a set of `N`. -/
theorem arith_real {R : E1154.CTM.Oracle → ℕ → Prop} (h : E1154.CTM.Arith R)
    {O : E1154.CTM.Oracle} (hO : ∀ i, Real N (O i)) : Real N {n | R O n} := by
  have hT : STerm N (fun ρ : ℕ → ZFSet.{u} => {n | R (fun i => rd ℕ (ρ i)) n}) :=
    arith_definable_gen h (fun i => i + 1) (Term.ofDef (.var 0))
  have := STerm.real_of hT (ρ := fun i => st.{u} (O i)) hO
  simpa only [rd_st] using this

end ForcingToolkit.CTM
