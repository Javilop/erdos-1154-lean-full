import Mathlib
import E1154.CTM.Definable.ArithBridge
import E1154.CTM.CodedStep
import E1154.CTM.RealsArith

/-!
# The run of the process inside a transitive model (WP5)

The coded step of the run (`CodedStep`) is uniformly arithmetical. With WP1's bridge, extended
here to oracles given by set terms (`arith_definable_sterm`), the step relation of the run is
definable over a transitive model `N` (`definable_relZ`). Internal dependent choice
(topology-by-example `exists_sequence_of_definable`) then gives a sequence of `N` whose terms are
the packed codes of the states of the ambient run (`exists_run_in`), provided the process
selects its parameters with a selector `F ∈ N` on the subsets of `Y` coded in `N` (`selOf`).

Search record (25 Dec 2026): topology-by-example `Internal.DependentChoice`
(`exists_sequence_of_definable`), `Internal.Selector` (`exists_selector_of_definable`),
`FilterMiller` (`Term`, `STerm`, `ex_coded`, `zfdef`), WP1 `ArithBridge` (the induction of
`arith_definable_gen`, generalised here from variables to set terms), WP1 `RealsArith`
(`rd_realCode`, `pair_mem_flat`, `rd_st_flat`), WP1 `DimensionIn` (the selector pattern). The
rest is new.
-/

universe u

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller

namespace ForcingToolkit.CTM

variable {N : Set ZFSet.{u}} [TransitiveModel N]

/-- **Arithmetical relations at oracles given by set terms are definable.** -/
theorem arith_definable_sterm {R : E1154.CTM.Oracle → ℕ → Prop} (h : E1154.CTM.Arith R) :
    ∀ (S : ℕ → (ℕ → ZFSet.{u}) → Set ℕ), (∀ i, STerm N (S i)) →
      ∀ {t : (ℕ → ZFSet.{u}) → ℕ}, Term N t →
        DefinablePred N (fun ρ => R (fun i => S i ρ) (t ρ)) := by
  induction h with
  | @prim p hp =>
    intro S hS t ht
    classical
    have hF : Nat.Primrec (fun n => if p n then 1 else 0) :=
      Primrec.nat_iff.mp (Primrec.ite hp (Primrec.const 1) (Primrec.const 0))
    refine ((Term.primrec hF ht).eq (Term.const 1)).of_iff fun ρ _ => ?_
    by_cases hpt : p (t ρ) <;> simp [hpt]
  | @mem i f hf =>
    intro S hS t ht
    exact Term.mem (Term.primrec (Primrec.nat_iff.mp hf) ht) (hS i)
  | not _ ih =>
    intro S hS t ht
    exact (ih S hS ht).not
  | and _ _ ih ih' =>
    intro S hS t ht
    exact (ih S hS ht).and (ih' S hS ht)
  | @ex R _ ih =>
    intro S hS t ht
    exact ex_coded (P := fun m ρ => R (fun i => S i ρ) (Nat.pair (t ρ) m))
      (ih (fun i ρ => S i (fun n => ρ (n + 1))) (fun i => (hS i).shift)
        (Term.natPair ht.shift (Term.ofDef (.var 0))))
  | @comp R f _ hf ih =>
    intro S hS t ht
    exact ih S hS (Term.primrec (Primrec.nat_iff.mp hf) ht)
  | congr _ e ih =>
    intro S hS t ht
    exact (ih S hS ht).of_iff fun ρ _ => e _ _

end ForcingToolkit.CTM

namespace E1154.CTM

open ForcingToolkit.CTM E1154

noncomputable section

/-! ## Oracles from codes of WP1 -/

/-- The code of a real of WP1 is a dyadic cut oracle. -/
theorem isCutCode_rd_realCode (x : ℝ) : IsCutCode (rd ℕ (realCode.{u} x)) x := by
  intro a b n
  rw [rd_realCode, pair_mem_flat]
  rfl

/-- The graph of a line code of WP1 is the line graph oracle. -/
theorem lineGraph_oracle (c : LineCode) (n ia ib : ℕ) :
    Nat.pair n (Nat.pair ia ib) ∈ rd ℕ (st.{u} (lineGraph c)) ↔ ((ia : ℤ) - ib) ∈ c n := by
  rw [rd_st_flat, pair_mem_flat]
  rfl

section Index

variable {I : Type} [LinearOrder I] (ι : I ↪ ℕ)

/-- The order of the index pulled back along `ι`. -/
def ordSet : Set ℕ := {n | ∃ i i' : I, n = Nat.pair (ι i) (ι i') ∧ i < i'}

/-- The range of `ι`. -/
def rngSet : Set ℕ := {m | ∃ i : I, ι i = m}

theorem pair_mem_ordSet (i i' : I) : Nat.pair (ι i) (ι i') ∈ ordSet ι ↔ i < i' := by
  constructor
  · rintro ⟨j, j', h, hj⟩
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h
    rwa [ι.injective h1, ι.injective h2]
  · exact fun h => ⟨i, i', rfl, h⟩

end Index

/-! ## The oracles of the tests inside the model -/

/-- The oracles of the tests: the packed state `x`, the coordinates `a`, `b` of the parameter,
and the fixed reals (digit code, line graph, order, range). -/
def orcZ (Dg Ln Od Rg x a b : ZFSet.{u}) : Oracle
  | 0 => rd ℕ x
  | 1 => rd ℕ Dg
  | 2 => rd ℕ a
  | 3 => rd ℕ b
  | 4 => rd ℕ Ln
  | 5 => rd ℕ Od
  | _ => rd ℕ Rg

variable {N : Set ZFSet.{u}} [TransitiveModel N]

theorem sterm_orcZ {Dg Ln Od Rg : ZFSet.{u}} (hDg : Dg ∈ N) (hLn : Ln ∈ N) (hOd : Od ∈ N)
    (hRg : Rg ∈ N) {tx ta tb : (ℕ → ZFSet.{u}) → ZFSet.{u}} (hx : DefTerm N tx)
    (ha : DefTerm N ta) (hb : DefTerm N tb) (i : ℕ) :
    STerm N (fun ρ => orcZ Dg Ln Od Rg (tx ρ) (ta ρ) (tb ρ) i) := by
  match i with
  | 0 => exact STerm.ofDef hx
  | 1 => exact STerm.ofDef (.const hDg)
  | 2 => exact STerm.ofDef ha
  | 3 => exact STerm.ofDef hb
  | 4 => exact STerm.ofDef (.const hLn)
  | 5 => exact STerm.ofDef (.const hOd)
  | _ + 6 => exact STerm.ofDef (.const hRg)

/-- The data of the run inside the model. -/
structure RunData where
  E : ExcData
  i₀ : ℕ
  ℓ0 : ℕ
  Dg : ZFSet.{u}
  Ln : ZFSet.{u}
  Od : ZFSet.{u}
  Rg : ZFSet.{u}
  C : ZFSet.{u}
  F : ZFSet.{u}

/-- The data are in the model and the numeric data are primitive recursive. -/
structure RunData.OK (N : Set ZFSet.{u}) (Δ : RunData.{u}) : Prop where
  prim : Δ.E.Prim
  Dg : Δ.Dg ∈ N
  Ln : Δ.Ln ∈ N
  Od : Δ.Od ∈ N
  Rg : Δ.Rg ∈ N
  C : Δ.C ∈ N
  F : Δ.F ∈ N

/-- The success test inside the model, at time `k`, state `x`, parameter `w`. -/
def SucZ (N : Set ZFSet.{u}) (Δ : RunData.{u}) (k x w : ZFSet.{u}) : Prop :=
  ∃ a ∈ N, ∃ b ∈ N, w = ZFSet.pair a b ∧
    SucC Δ.E Δ.i₀ (orcZ Δ.Dg Δ.Ln Δ.Od Δ.Rg x a b) (Δ.ℓ0 + (Nat.unpair (de ℕ k)).1)

/-- Membership of the number `n` in the next state, inside the model. -/
def StepZ (N : Set ZFSet.{u}) (Δ : RunData.{u}) (k x n : ZFSet.{u}) : Prop :=
  ∃ S ∈ N, S ⊆ Δ.C ∧ (∀ w ∈ Δ.C, w ∈ S ↔ SucZ N Δ k x w) ∧
    ((∃ z ∈ N, ZFSet.pair S z ∈ Δ.F ∧ z ∈ S ∧ ∃ a ∈ N, ∃ b ∈ N, z = ZFSet.pair a b ∧
      NextC Δ.E.toHitData Δ.i₀ (orcZ Δ.Dg Δ.Ln Δ.Od Δ.Rg x a b)
        (Δ.ℓ0 + (Nat.unpair (de ℕ k)).1) (de ℕ n)) ∨
     (S = ∅ ∧ n ∈ x))

/-- The step relation of the run inside the model. -/
def RelZ (N : Set ZFSet.{u}) (Δ : RunData.{u}) (k x y : ZFSet.{u}) : Prop :=
  ∀ n ∈ ZFSet.omega, n ∈ y ↔ StepZ N Δ k x n

theorem primrec_vis (ℓ0 : ℕ) : Nat.Primrec fun n => ℓ0 + (Nat.unpair n).1 :=
  Primrec.nat_iff.mp (Primrec.nat_add.comp (Primrec.const ℓ0) (Primrec.fst.comp Primrec.unpair))

theorem definable_sucZ {Δ : RunData.{u}} (hΔ : Δ.OK N) : Definable3 N (SucZ N Δ) := by
  have hS : DefinablePred N (fun ρ => SucC Δ.E Δ.i₀ (orcZ Δ.Dg Δ.Ln Δ.Od Δ.Rg (ρ 3) (ρ 1) (ρ 0))
      (Δ.ℓ0 + (Nat.unpair (de ℕ (ρ 2))).1)) :=
    arith_definable_sterm (arith_sucC hΔ.prim Δ.i₀).toArith
      (fun i ρ => orcZ Δ.Dg Δ.Ln Δ.Od Δ.Rg (ρ 3) (ρ 1) (ρ 0) i)
      (sterm_orcZ hΔ.Dg hΔ.Ln hΔ.Od hΔ.Rg (.var 3) (.var 1) (.var 0))
      (Term.primrec (primrec_vis Δ.ℓ0) (Term.ofDef (.var 2)))
  unfold Definable3 SucZ
  zfdef [hS]

theorem definable_stepZ {Δ : RunData.{u}} (hΔ : Δ.OK N) : Definable3 N (StepZ N Δ) := by
  have hC := hΔ.C
  have hF := hΔ.F
  have hsuc := definable_sucZ hΔ
  have hN : DefinablePred N (fun ρ => NextC Δ.E.toHitData Δ.i₀
      (orcZ Δ.Dg Δ.Ln Δ.Od Δ.Rg (ρ 5) (ρ 1) (ρ 0)) (Δ.ℓ0 + (Nat.unpair (de ℕ (ρ 4))).1)
      (de ℕ (ρ 6))) :=
    (arith_definable_sterm (ArithOn.toArith₂ (arith_nextC hΔ.prim.hit Δ.i₀))
      (fun i ρ => orcZ Δ.Dg Δ.Ln Δ.Od Δ.Rg (ρ 5) (ρ 1) (ρ 0) i)
      (sterm_orcZ hΔ.Dg hΔ.Ln hΔ.Od hΔ.Rg (.var 5) (.var 1) (.var 0))
      (Term.natPair (Term.primrec (primrec_vis Δ.ℓ0) (Term.ofDef (.var 4)))
        (Term.ofDef (.var 6)))).of_iff fun ρ _ => by simp only [Nat.unpair_pair]
  unfold Definable3 StepZ
  zfdef [hsuc, hN]

theorem definable_relZ {Δ : RunData.{u}} (hΔ : Δ.OK N) : Definable3 N (RelZ N Δ) := by
  have hstep := definable_stepZ hΔ
  unfold Definable3 RelZ
  zfdef [hstep]

end

end E1154.CTM
