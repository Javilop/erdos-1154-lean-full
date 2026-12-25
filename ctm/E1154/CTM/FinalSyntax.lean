import Mathlib
import TopologyByExample.Forcing.Layer007

/-!
# Uniform formulas with arithmetic, for faithful sentences (WP3, S19; generic)

A deep embedding `UF` of first-order formulas over `ZFSet`, with bounded and unbounded
quantifiers. Every `UF` is realised uniformly over all transitive classes (`UF.pure`, through the
combinators `PureDelta0`/`PureFormula` of topology-by-example). Variables are de Bruijn indices,
and `UF.rename` moves a formula to other indices (`eval_rename`), so formulas are written once as
templates and placed anywhere.

On top of it, arithmetic on `ω` inside every transitive model:
* `recT`: functions given by primitive recursion, as the `Σ₁` statement "some finite set of
  triples justifies the value". Each member of the set is justified by an earlier one, so the
  value is right in every transitive class (soundness, by induction on `ℕ`). The finite set exists
  in every transitive model (completeness, since finite sets of numerals are in the model).
* `addT`, `mulT`, `powT` (`m + n`, `m * n`, `m ^ n`) and `pairT` (`Nat.pair`);
* `ATm`, arithmetic terms, compiled by `valF` with `valF_iff`. Then `ltF`, `leF`, `eqF` compare
  terms. Quantifiers over `ω` are bounded quantifiers once `ω` is a variable, so every
  arithmetical statement becomes a uniform formula with the right meaning in every transitive
  model.
* `countT`: the number of `i < N` satisfying a formula.

## Search record (25 Dec 2026)

* topology-by-example@`bc1c08a`: `PureDelta0`/`PureFormula` (`Layer007`) have set-theoretic `Δ₀`
  predicates (`isPair`, `isSucc`, `isOmega`, `isNat`, `isFunc`, …) but no arithmetic on `ω`.
  `FilterMiller.Calculus` (`Term.add`, `Term.mul`, `Term.pow`, `Term.natPair`) gives arithmetic as
  `DefinablePred N`. That is definability with parameters in one model `N`, with the formula
  chosen per model, so it cannot give one sentence for all models. Ordinal addition is
  `Definable3 M` (`Layer006`), likewise per model.
* lanxinge/YesMetaZFC@`fdf328e5`: internal naturals and arithmetic (`KP/Natural.lean`) in its own
  DSL (`set_predicate`, `theoremₛ`) over its own `Structure` semantics. Not portable to
  `ZFFormula`/`Realize`.
* FormalizedFormalLogic/Foundation (`551b8952f`): `SetTheory/NaturalNumberRec.lean` defines
  recursion on `ω` through computation sequences, for its own language `ℒₛₑₜ` and on Mathlib
  `b19a33d`, so it cannot be imported next to topology-by-example. `recT` uses the same idea
  (finite computation records as witnesses), restated for `ZFFormula`.
* Mathlib `ModelTheory` (`Language.order`, definable sets): no link to `ZFSet` or transitive
  classes.
* `gh search code --language lean` for "PureFormula Nat.pair", "Delta0 addition omega ZFSet",
  "uniform formula transitive model arithmetic": no match.
-/

set_option linter.unusedSimpArgs false

universe u

namespace ForcingToolkit.CTM

open TopologyByExample.Forcing

/-- Uniform formulas over `ZFSet`: atoms of topology-by-example's `Δ₀` library, connectives,
quantifiers bounded by a variable, and quantifiers over the whole class. -/
inductive UF : Type
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | isPair (x y p : ℕ)
  | isSucc (x y : ℕ)
  | isEmpty (i : ℕ)
  | isOmega (i : ℕ)
  | not (φ : UF)
  | and (φ ψ : UF)
  | or (φ ψ : UF)
  | imp (φ ψ : UF)
  | bex (k : ℕ) (φ : UF)
  | ball (k : ℕ) (φ : UF)
  | ex (φ : UF)
  | all (φ : UF)

namespace UF

/-- The meaning of a formula in a class `T` under an assignment. -/
def eval : UF → Set ZFSet.{u} → (ℕ → ZFSet.{u}) → Prop
  | mem i j => fun _ ρ => ρ i ∈ ρ j
  | eq i j => fun _ ρ => ρ i = ρ j
  | isPair x y p => fun _ ρ => ρ p = ZFSet.pair (ρ x) (ρ y)
  | isSucc x y => fun _ ρ => ρ y = insert (ρ x) (ρ x)
  | isEmpty i => fun _ ρ => ρ i = ∅
  | isOmega i => fun _ ρ => ρ i = ZFSet.omega
  | not φ => fun T ρ => ¬ φ.eval T ρ
  | and φ ψ => fun T ρ => φ.eval T ρ ∧ ψ.eval T ρ
  | or φ ψ => fun T ρ => φ.eval T ρ ∨ ψ.eval T ρ
  | imp φ ψ => fun T ρ => φ.eval T ρ → ψ.eval T ρ
  | bex k φ => fun T ρ => ∃ x ∈ ρ k, φ.eval T (envCons x ρ)
  | ball k φ => fun T ρ => ∀ x ∈ ρ k, φ.eval T (envCons x ρ)
  | ex φ => fun T ρ => ∃ x ∈ T, φ.eval T (envCons x ρ)
  | all φ => fun T ρ => ∀ x ∈ T, φ.eval T (envCons x ρ)

/-- Every formula is realised by one `ZFFormula`, uniformly over all transitive classes. -/
theorem pure : ∀ φ : UF, PureFormula.{u} φ.eval
  | mem i j => (PureDelta0.mem i j).toPureFormula
  | eq i j => (PureDelta0.eq i j).toPureFormula
  | isPair x y p => (PureDelta0.isPair x y p).toPureFormula
  | isSucc x y => (PureDelta0.isSucc x y).toPureFormula
  | isEmpty i => (PureDelta0.isEmpty i).toPureFormula
  | isOmega i => (PureDelta0.isOmega i).toPureFormula
  | not φ => (pure φ).not
  | and φ ψ => (pure φ).and (pure ψ)
  | or φ ψ => (pure φ).or (pure ψ)
  | imp φ ψ => (pure φ).imp (pure ψ)
  | bex k φ => (pure φ).bex k
  | ball k φ => (pure φ).ball k
  | ex φ => (pure φ).ex
  | all φ => (pure φ).all

/-- A renaming moved under one binder. -/
def liftR (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f n + 1

/-- Renaming the free variables. -/
def rename : UF → (ℕ → ℕ) → UF
  | mem i j, f => mem (f i) (f j)
  | eq i j, f => eq (f i) (f j)
  | isPair x y p, f => isPair (f x) (f y) (f p)
  | isSucc x y, f => isSucc (f x) (f y)
  | isEmpty i, f => isEmpty (f i)
  | isOmega i, f => isOmega (f i)
  | not φ, f => not (φ.rename f)
  | and φ ψ, f => and (φ.rename f) (ψ.rename f)
  | or φ ψ, f => or (φ.rename f) (ψ.rename f)
  | imp φ ψ, f => imp (φ.rename f) (ψ.rename f)
  | bex k φ, f => bex (f k) (φ.rename (liftR f))
  | ball k φ, f => ball (f k) (φ.rename (liftR f))
  | ex φ, f => ex (φ.rename (liftR f))
  | all φ, f => all (φ.rename (liftR f))

theorem envCons_comp_liftR (x : ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) (f : ℕ → ℕ) :
    envCons x ρ ∘ liftR f = envCons x (ρ ∘ f) := by
  funext n
  cases n <;> rfl

@[simp] theorem eval_rename (φ : UF) (f : ℕ → ℕ) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (φ.rename f).eval T ρ ↔ φ.eval T (ρ ∘ f) := by
  induction φ generalizing f ρ with
  | mem | eq | isPair | isSucc | isEmpty | isOmega => rfl
  | not φ ih => exact not_congr (ih f ρ)
  | and φ ψ ih1 ih2 => exact and_congr (ih1 f ρ) (ih2 f ρ)
  | or φ ψ ih1 ih2 => exact or_congr (ih1 f ρ) (ih2 f ρ)
  | imp φ ψ ih1 ih2 => exact imp_congr (ih1 f ρ) (ih2 f ρ)
  | bex k φ ih =>
    simp only [rename, eval, ih, envCons_comp_liftR]
    rfl
  | ball k φ ih =>
    simp only [rename, eval, ih, envCons_comp_liftR]
    rfl
  | ex φ ih => simp only [rename, eval, ih, envCons_comp_liftR]
  | all φ ih => simp only [rename, eval, ih, envCons_comp_liftR]

/-- The renaming sending variable `v` to the `v`-th entry of a list. -/
def inst (l : List ℕ) : ℕ → ℕ := fun v => l.getD v 0

/-- A template placed at the indices of a list. -/
def at_ (φ : UF) (l : List ℕ) : UF := φ.rename (inst l)

@[simp] theorem eval_at (φ : UF) (l : List ℕ) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (φ.at_ l).eval T ρ ↔ φ.eval T (fun v => ρ (l.getD v 0)) :=
  eval_rename φ _ T ρ

@[simp] theorem eval_mem (i j : ℕ) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (mem i j).eval T ρ ↔ ρ i ∈ ρ j := Iff.rfl
@[simp] theorem eval_eq (i j : ℕ) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (eq i j).eval T ρ ↔ ρ i = ρ j := Iff.rfl
@[simp] theorem eval_isPair (x y p : ℕ) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (isPair x y p).eval T ρ ↔ ρ p = ZFSet.pair (ρ x) (ρ y) := Iff.rfl
@[simp] theorem eval_isSucc (x y : ℕ) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (isSucc x y).eval T ρ ↔ ρ y = insert (ρ x) (ρ x) := Iff.rfl
@[simp] theorem eval_isEmpty (i : ℕ) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (isEmpty i).eval T ρ ↔ ρ i = ∅ := Iff.rfl
@[simp] theorem eval_isOmega (i : ℕ) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (isOmega i).eval T ρ ↔ ρ i = ZFSet.omega := Iff.rfl
@[simp] theorem eval_not (φ : UF) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (not φ).eval T ρ ↔ ¬ φ.eval T ρ := Iff.rfl
@[simp] theorem eval_and (φ ψ : UF) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (and φ ψ).eval T ρ ↔ φ.eval T ρ ∧ ψ.eval T ρ := Iff.rfl
@[simp] theorem eval_or (φ ψ : UF) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (or φ ψ).eval T ρ ↔ φ.eval T ρ ∨ ψ.eval T ρ := Iff.rfl
@[simp] theorem eval_imp (φ ψ : UF) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (imp φ ψ).eval T ρ ↔ (φ.eval T ρ → ψ.eval T ρ) := Iff.rfl
@[simp] theorem eval_bex (k : ℕ) (φ : UF) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (bex k φ).eval T ρ ↔ ∃ x ∈ ρ k, φ.eval T (envCons x ρ) := Iff.rfl
@[simp] theorem eval_ball (k : ℕ) (φ : UF) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (ball k φ).eval T ρ ↔ ∀ x ∈ ρ k, φ.eval T (envCons x ρ) := Iff.rfl
@[simp] theorem eval_ex (φ : UF) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (ex φ).eval T ρ ↔ ∃ x ∈ T, φ.eval T (envCons x ρ) := Iff.rfl
@[simp] theorem eval_all (φ : UF) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (all φ).eval T ρ ↔ ∀ x ∈ T, φ.eval T (envCons x ρ) := Iff.rfl

/-- `iff` as a derived connective. -/
def iff (φ ψ : UF) : UF := and (imp φ ψ) (imp ψ φ)

@[simp] theorem eval_iff (φ ψ : UF) (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    (iff φ ψ).eval T ρ ↔ (φ.eval T ρ ↔ ψ.eval T ρ) := by
  simp only [iff, eval_and, eval_imp, iff_def]

end UF

open UF

/-- Unfold the meaning of formulas, list lookups and assignments. -/
syntax "uf_simp" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| uf_simp $[$loc]?) => `(tactic| simp only [UF.eval_mem, UF.eval_eq,
      UF.eval_isPair, UF.eval_isSucc, UF.eval_isEmpty, UF.eval_isOmega, UF.eval_not, UF.eval_and,
      UF.eval_or, UF.eval_imp, UF.eval_bex, UF.eval_ball, UF.eval_ex, UF.eval_all, UF.eval_iff,
      UF.eval_at, List.getD_cons_zero, List.getD_cons_succ, envCons_zero, envCons_succ] $[$loc]?)

/-! ## Numerals and finite sets inside models -/

theorem zfNat_succ' (n : ℕ) : zfNat.{u} (n + 1) = insert (zfNat n) (zfNat n) := rfl

theorem zfNat_eq_empty_iff {n : ℕ} : zfNat.{u} n = ∅ ↔ n = 0 := by
  cases n with
  | zero => exact iff_of_true rfl rfl
  | succ n =>
    refine iff_of_false (fun h => ?_) (Nat.succ_ne_zero n)
    have hm : zfNat.{u} n ∈ zfNat.{u} (n + 1) := ZFSet.mem_insert _ _
    rw [h] at hm
    simp at hm

theorem insert_self_eq_zfNat_iff {x : ZFSet.{u}} (hx : x ∈ ZFSet.omega) {n : ℕ} :
    insert x x = zfNat.{u} n ↔ ∃ m, n = m + 1 ∧ x = zfNat m := by
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hx
  rw [← zfNat_succ']
  constructor
  · intro h
    exact ⟨k, (zfNat_injective h).symm, rfl⟩
  · rintro ⟨m, rfl, hm⟩
    rw [zfNat_injective hm]

theorem zfNat_mem_model {T : Set ZFSet.{u}} [TransitiveModel T] (n : ℕ) : zfNat.{u} n ∈ T :=
  TransitiveModel.trans TransitiveModel.omega_mem (zfNat_mem_omega n)

/-- The finite set with the members of a list. -/
def finZ : List ZFSet.{u} → ZFSet.{u}
  | [] => ∅
  | x :: l => insert x (finZ l)

@[simp] theorem mem_finZ {l : List ZFSet.{u}} {y : ZFSet.{u}} : y ∈ finZ l ↔ y ∈ l := by
  induction l with
  | nil => simp [finZ]
  | cons x l ih => simp [finZ, ih]

theorem finZ_mem {T : Set ZFSet.{u}} [TransitiveModel T] {l : List ZFSet.{u}}
    (h : ∀ x ∈ l, x ∈ T) : finZ l ∈ T := by
  induction l with
  | nil => exact TransitiveModel.empty_mem T
  | cons x l ih =>
    exact TransitiveModel.insert_mem (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-! ## Pairs and triples -/

/-- `e = (a, (b, c))`; variables `a b c e`. -/
def tripleT : UF := bex 3 (bex 0 (and (isPair 3 4 0) (isPair 2 0 5)))

theorem tripleT_iff (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    tripleT.eval T ρ ↔ ρ 3 = ZFSet.pair (ρ 0) (ZFSet.pair (ρ 1) (ρ 2)) := by
  simp only [tripleT]
  uf_simp
  constructor
  · rintro ⟨s, -, q, -, hq, he⟩
    rw [he, hq]
  · intro h
    refine ⟨{ρ 0, ZFSet.pair (ρ 1) (ρ 2)}, ?_, ZFSet.pair (ρ 1) (ρ 2), ?_, rfl, h⟩
    · rw [h]
      simp [ZFSet.pair]
    · simp

/-- `(a, (b, c)) ∈ g`; variables `a b c g`. -/
def tmemT : UF := bex 3 (tripleT.at_ [1, 2, 3, 0])

theorem tmemT_iff (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    tmemT.eval T ρ ↔ ZFSet.pair (ρ 0) (ZFSet.pair (ρ 1) (ρ 2)) ∈ ρ 3 := by
  simp only [tmemT]
  uf_simp
  simp only [tripleT_iff, List.getD_cons_zero, List.getD_cons_succ, envCons_zero, envCons_succ]
  exact ⟨fun ⟨_, hx, h⟩ => h ▸ hx, fun h => ⟨_, h, rfl⟩⟩

/-- `(a, b) ∈ g`; variables `a b g`. -/
def pmemT : UF := bex 2 (isPair 1 2 0)

theorem pmemT_iff (T : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    pmemT.eval T ρ ↔ ZFSet.pair (ρ 0) (ρ 1) ∈ ρ 2 := by
  simp only [pmemT]
  uf_simp
  exact ⟨fun ⟨_, hx, h⟩ => h ▸ hx, fun h => ⟨_, h, rfl⟩⟩

/-! ## Primitive recursion -/

/-- The function `F a 0 = b a`, `F a (n + 1) = s a (F a n)`. -/
def piter (b : ℕ → ℕ) (s : ℕ → ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => b a
  | n + 1 => s a (piter b s a n)

/-- Every member of the set `g` (variable `0`) is a triple `(m, (n, k))` of numerals (`ω` is
variable `1`) justified by `base` (`n = 0`, variables `w m k`) or by a member `(m, (n - 1, j))`
of `g` and `step` (variables `w m j k`). -/
def justT (base step : UF) : UF :=
  ball 0 (bex 2 (bex 3 (bex 4 (and (tripleT.at_ [2, 1, 0, 3])
    (or (and (isEmpty 1) (base.at_ [5, 2, 0]))
      (bex 5 (bex 6 (and (isSucc 1 3) (and (tmemT.at_ [4, 1, 0, 6])
        (step.at_ [7, 4, 0, 2]))))))))))

/-- `k = F m n` for the function `F` given by `base` and `step`; variables `w m n k`, with
`w = ω`. -/
def recT (base step : UF) : UF := ex (and (justT base step) (tmemT.at_ [2, 3, 4, 0]))

section Rec

variable {T : Set ZFSet.{u}} {base step : UF} {b : ℕ → ℕ} {s : ℕ → ℕ → ℕ}

/-- Hypothesis on a formula: it states `k = b m` for numerals (variables `w m k`). -/
def BaseSpec (T : Set ZFSet.{u}) (base : UF) (b : ℕ → ℕ) : Prop :=
  ∀ (ρ : ℕ → ZFSet.{u}) (a c : ℕ), ρ 0 = ZFSet.omega → ρ 1 = zfNat a → ρ 2 = zfNat c →
    (base.eval T ρ ↔ c = b a)

/-- Hypothesis on a formula: it states `k = s m j` for numerals (variables `w m j k`). -/
def StepSpec (T : Set ZFSet.{u}) (step : UF) (s : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ρ : ℕ → ZFSet.{u}) (a j c : ℕ), ρ 0 = ZFSet.omega → ρ 1 = zfNat a → ρ 2 = zfNat j →
    ρ 3 = zfNat c → (step.eval T ρ ↔ c = s a j)

theorem justT_sound (hb : BaseSpec T base b) (hs : StepSpec T step s) {σ : ℕ → ZFSet.{u}}
    (hσ : σ 1 = ZFSet.omega) (hJ : (justT base step).eval T σ) :
    ∀ n a (z : ZFSet.{u}), ZFSet.pair (zfNat a) (ZFSet.pair (zfNat n) z) ∈ σ 0 →
      z = zfNat (piter b s a n) := by
  simp only [justT] at hJ
  uf_simp at hJ
  simp only [tripleT_iff, tmemT_iff, List.getD_cons_zero, List.getD_cons_succ, envCons_zero,
    envCons_succ, hσ] at hJ
  intro n
  induction n with
  | zero =>
    intro a z hz
    obtain ⟨m', hm', n', hn', k', hk', he, hcase⟩ := hJ _ hz
    obtain ⟨h1, h2'⟩ := ZFSet.pair_inj.mp he
    obtain ⟨h2, h3⟩ := ZFSet.pair_inj.mp h2'
    obtain ⟨c, rfl⟩ := mem_omega_iff.mp hk'
    rcases hcase with ⟨-, hbase⟩ | ⟨p, hp, j, -, hsucc, -⟩
    · rw [hb _ a c (by simp [hσ]) (by simp [h1]) (by simp)] at hbase
      rw [h3, hbase]
      rfl
    · rw [← h2] at hsucc
      exact absurd ((insert_self_eq_zfNat_iff hp).mp hsucc.symm) (by simp)
  | succ n ih =>
    intro a z hz
    obtain ⟨m', hm', n', hn', k', hk', he, hcase⟩ := hJ _ hz
    obtain ⟨h1, h2'⟩ := ZFSet.pair_inj.mp he
    obtain ⟨h2, h3⟩ := ZFSet.pair_inj.mp h2'
    obtain ⟨c, rfl⟩ := mem_omega_iff.mp hk'
    rcases hcase with ⟨hempty, -⟩ | ⟨p, hp, j, hj, hsucc, hmem, hstep⟩
    · rw [← h2, zfNat_eq_empty_iff] at hempty
      exact absurd hempty (Nat.succ_ne_zero n)
    · rw [← h2] at hsucc
      obtain ⟨m, hm, rfl⟩ := (insert_self_eq_zfNat_iff hp).mp hsucc.symm
      obtain rfl : n = m := by omega
      rw [← h1] at hmem
      have hj' := ih a j hmem
      rw [hs _ a (piter b s a n) c (by simp [hσ]) (by simp [h1]) (by simp [hj']) (by simp)]
        at hstep
      rw [h3, hstep]
      rfl

theorem justT_complete [TransitiveModel T] (hb : BaseSpec T base b) (hs : StepSpec T step s)
    (ρ : ℕ → ZFSet.{u}) (hw : ρ 0 = ZFSet.omega) (a n : ℕ) :
    ∃ g ∈ T, (justT base step).eval T (envCons g ρ) ∧
      ZFSet.pair (zfNat a) (ZFSet.pair (zfNat n) (zfNat (piter b s a n))) ∈ g := by
  let tr : ℕ → ZFSet.{u} := fun i =>
    ZFSet.pair (zfNat a) (ZFSet.pair (zfNat i) (zfNat (piter b s a i)))
  refine ⟨finZ ((List.range (n + 1)).map tr), finZ_mem ?_, ?_, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨i, -, rfl⟩
    exact TransitiveModel.pair_mem (zfNat_mem_model a)
      (TransitiveModel.pair_mem (zfNat_mem_model i) (zfNat_mem_model _))
  · simp only [justT]
    uf_simp
    simp only [tripleT_iff, tmemT_iff, List.getD_cons_zero, List.getD_cons_succ, envCons_zero,
      envCons_succ, hw]
    intro e he
    simp only [mem_finZ, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    refine ⟨zfNat a, zfNat_mem_omega a, zfNat i, zfNat_mem_omega i, zfNat (piter b s a i),
      zfNat_mem_omega _, rfl, ?_⟩
    cases i with
    | zero =>
      left
      refine ⟨rfl, ?_⟩
      rw [hb _ a (piter b s a 0) (by simp [hw]) (by simp) (by simp)]
      rfl
    | succ q =>
      right
      refine ⟨zfNat q, zfNat_mem_omega q, zfNat (piter b s a q), zfNat_mem_omega _, rfl, ?_, ?_⟩
      · simp only [mem_finZ, List.mem_map, List.mem_range]
        exact ⟨q, by omega, rfl⟩
      · rw [hs _ a (piter b s a q) (piter b s a (q + 1)) (by simp [hw]) (by simp) (by simp)
          (by simp)]
        rfl
  · simp only [mem_finZ, List.mem_map, List.mem_range]
    exact ⟨n, by omega, rfl⟩

/-- **Primitive recursion inside every transitive model.** -/
theorem recT_iff [TransitiveModel T] (hb : BaseSpec T base b) (hs : StepSpec T step s)
    (ρ : ℕ → ZFSet.{u}) {a n : ℕ} (hw : ρ 0 = ZFSet.omega) (hm : ρ 1 = zfNat a)
    (hn : ρ 2 = zfNat n) : (recT base step).eval T ρ ↔ ρ 3 = zfNat (piter b s a n) := by
  simp only [recT]
  uf_simp
  simp only [tmemT_iff, List.getD_cons_zero, List.getD_cons_succ, envCons_zero, envCons_succ,
    hm, hn]
  constructor
  · rintro ⟨g, -, hJ, hmem⟩
    exact justT_sound hb hs (σ := envCons g ρ) (by simp [hw]) hJ n a _ hmem
  · intro h
    obtain ⟨g, hg, hJ, hmem⟩ := justT_complete hb hs ρ hw a n
    exact ⟨g, hg, hJ, h ▸ hmem⟩

end Rec

/-! ## Addition, multiplication, powers and pairing -/

/-- `k = m + n`; variables `w m n k`, with `w = ω`. -/
def addT : UF := recT (eq 2 1) (isSucc 2 3)

/-- `k = m * n`; variables `w m n k`. -/
def mulT : UF := recT (isEmpty 2) (addT.at_ [0, 2, 1, 3])

/-- `k = 1`; variables `w m k`. -/
def oneT : UF := bex 2 (and (isEmpty 0) (isSucc 0 3))

/-- `k = m ^ n`; variables `w m n k`. -/
def powT : UF := recT oneT (mulT.at_ [0, 2, 1, 3])

section Arith

variable {T : Set ZFSet.{u}}

theorem piter_add (a n : ℕ) : piter (fun a => a) (fun _ j => j + 1) a n = a + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [piter, ih]; omega

theorem piter_mul (a n : ℕ) : piter (fun _ => 0) (fun a j => j + a) a n = a * n := by
  induction n with
  | zero => simp [piter]
  | succ n ih => simp only [piter, ih, Nat.mul_succ]

theorem piter_pow (a n : ℕ) : piter (fun _ => 1) (fun a j => j * a) a n = a ^ n := by
  induction n with
  | zero => simp [piter]
  | succ n ih => simp only [piter, ih, pow_succ]

theorem addT_iff [TransitiveModel T] (ρ : ℕ → ZFSet.{u}) {a n : ℕ} (hw : ρ 0 = ZFSet.omega)
    (hm : ρ 1 = zfNat a) (hn : ρ 2 = zfNat n) : addT.eval T ρ ↔ ρ 3 = zfNat (a + n) := by
  rw [addT, recT_iff (b := fun a => a) (s := fun _ j => j + 1) _ _ ρ hw hm hn, piter_add]
  · intro σ a c _ h1 h2
    simp only [UF.eval_eq, h1, h2]
    exact ⟨fun h => zfNat_injective h, fun h => h ▸ rfl⟩
  · intro σ a j c _ _ h2 h3
    simp only [UF.eval_isSucc, h2, h3, ← zfNat_succ']
    exact ⟨fun h => zfNat_injective h, fun h => h ▸ rfl⟩

theorem mulT_iff [TransitiveModel T] (ρ : ℕ → ZFSet.{u}) {a n : ℕ} (hw : ρ 0 = ZFSet.omega)
    (hm : ρ 1 = zfNat a) (hn : ρ 2 = zfNat n) : mulT.eval T ρ ↔ ρ 3 = zfNat (a * n) := by
  rw [mulT, recT_iff (b := fun _ => 0) (s := fun a j => j + a) _ _ ρ hw hm hn, piter_mul]
  · intro σ a c _ _ h2
    simp only [UF.eval_isEmpty, h2, zfNat_eq_empty_iff]
  · intro σ a j c h0 h1 h2 h3
    rw [UF.eval_at, addT_iff _ (by simpa using h0) (by simpa using h2) (by simpa using h1)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, h3]
    exact ⟨fun h => zfNat_injective h, fun h => h ▸ rfl⟩

theorem oneT_iff (ρ : ℕ → ZFSet.{u}) {c : ℕ} (hk : ρ 2 = zfNat c) :
    oneT.eval T ρ ↔ c = 1 := by
  simp only [oneT]
  uf_simp
  rw [hk]
  constructor
  · rintro ⟨z, -, rfl, h⟩
    exact zfNat_injective (h.trans rfl)
  · rintro rfl
    exact ⟨∅, ZFSet.mem_insert _ _, rfl, rfl⟩

theorem powT_iff [TransitiveModel T] (ρ : ℕ → ZFSet.{u}) {a n : ℕ} (hw : ρ 0 = ZFSet.omega)
    (hm : ρ 1 = zfNat a) (hn : ρ 2 = zfNat n) : powT.eval T ρ ↔ ρ 3 = zfNat (a ^ n) := by
  rw [powT, recT_iff (b := fun _ => 1) (s := fun a j => j * a) _ _ ρ hw hm hn, piter_pow]
  · intro σ a c _ _ h2
    exact oneT_iff σ h2
  · intro σ a j c h0 h1 h2 h3
    rw [UF.eval_at, mulT_iff _ (by simpa using h0) (by simpa using h2) (by simpa using h1)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, h3]
    exact ⟨fun h => zfNat_injective h, fun h => h ▸ rfl⟩

/-- `k = Nat.pair a b`; variables `w a b k`. -/
def pairT : UF :=
  bex 0 (bex 1 (or (and (mem 3 4) (and (mulT.at_ [2, 4, 4, 1]) (addT.at_ [2, 1, 3, 5])))
    (and (not (mem 3 4)) (and (mulT.at_ [2, 3, 3, 1])
      (and (addT.at_ [2, 1, 3, 0]) (addT.at_ [2, 0, 4, 5]))))))

theorem pairT_iff [TransitiveModel T] (ρ : ℕ → ZFSet.{u}) {a b : ℕ} (hw : ρ 0 = ZFSet.omega)
    (ha : ρ 1 = zfNat a) (hb : ρ 2 = zfNat b) : pairT.eval T ρ ↔ ρ 3 = zfNat (Nat.pair a b) := by
  simp only [pairT]
  uf_simp
  simp only [hw, ha, hb]
  rw [zfNat_mem_iff]
  unfold Nat.pair
  constructor
  · rintro ⟨u, hu, v, hv, h | h⟩
    · obtain ⟨hab, hmul, hadd⟩ := h
      rw [mulT_iff _ (a := b) (n := b) (by simp [hw]) (by simp [hb]) (by simp [hb])] at hmul
      simp only [List.getD_cons_zero, List.getD_cons_succ, envCons_zero, envCons_succ] at hmul
      rw [addT_iff _ (a := b * b) (n := a) (by simp [hw]) (by simp [hmul]) (by simp [ha])]
        at hadd
      simpa [hab] using hadd
    · obtain ⟨hab, hmul, hadd1, hadd2⟩ := h
      rw [mulT_iff _ (a := a) (n := a) (by simp [hw]) (by simp [ha]) (by simp [ha])] at hmul
      simp only [List.getD_cons_zero, List.getD_cons_succ, envCons_zero, envCons_succ] at hmul
      rw [addT_iff _ (a := a * a) (n := a) (by simp [hw]) (by simp [hmul]) (by simp [ha])]
        at hadd1
      simp only [List.getD_cons_zero, List.getD_cons_succ, envCons_zero, envCons_succ] at hadd1
      rw [addT_iff _ (a := a * a + a) (n := b) (by simp [hw]) (by simp [hadd1]) (by simp [hb])]
        at hadd2
      simpa [hab] using hadd2
  · intro h
    by_cases hab : a < b
    · refine ⟨zfNat (b * b), zfNat_mem_omega _, ∅, by simp [hw], Or.inl ⟨hab, ?_, ?_⟩⟩
      · rw [mulT_iff _ (a := b) (n := b) (by simp [hw]) (by simp [hb]) (by simp [hb])]
        simp
      · rw [addT_iff _ (a := b * b) (n := a) (by simp [hw]) (by simp) (by simp [ha])]
        simpa [hab] using h
    · refine ⟨zfNat (a * a), zfNat_mem_omega _, zfNat (a * a + a), zfNat_mem_omega _,
        Or.inr ⟨hab, ?_, ?_, ?_⟩⟩
      · rw [mulT_iff _ (a := a) (n := a) (by simp [hw]) (by simp [ha]) (by simp [ha])]
        simp
      · rw [addT_iff _ (a := a * a) (n := a) (by simp [hw]) (by simp) (by simp [ha])]
        simp
      · rw [addT_iff _ (a := a * a + a) (n := b) (by simp [hw]) (by simp) (by simp [hb])]
        simpa [hab] using h

end Arith

/-! ## Arithmetic terms -/

/-- Arithmetic terms; `var i` is the numeral at index `i` of the assignment. -/
inductive ATm : Type
  | var (i : ℕ)
  | zero
  | succ (a : ATm)
  | add (a b : ATm)
  | mul (a b : ATm)
  | pow (a b : ATm)
  | pair (a b : ATm)

namespace ATm

/-- The value of a term under a valuation of the variables. -/
def ev (ν : ℕ → ℕ) : ATm → ℕ
  | var i => ν i
  | zero => 0
  | succ a => a.ev ν + 1
  | add a b => a.ev ν + b.ev ν
  | mul a b => a.ev ν * b.ev ν
  | pow a b => a.ev ν ^ b.ev ν
  | pair a b => Nat.pair (a.ev ν) (b.ev ν)

/-- The variables of a term. -/
def vs : ATm → List ℕ
  | var i => [i]
  | zero => []
  | succ a => a.vs
  | add a b => a.vs ++ b.vs
  | mul a b => a.vs ++ b.vs
  | pow a b => a.vs ++ b.vs
  | pair a b => a.vs ++ b.vs

/-- `out = e`, with the variables of `e` read at offset `d` and `ω` at index `w`. -/
def valF : ATm → ℕ → ℕ → ℕ → UF
  | var i, d, _, out => UF.eq out (i + d)
  | zero, _, _, out => isEmpty out
  | succ a, d, w, out => bex w (and (valF a (d + 1) (w + 1) 0) (isSucc 0 (out + 1)))
  | add a b, d, w, out => bex w (bex (w + 1) (and (valF a (d + 2) (w + 2) 1)
      (and (valF b (d + 2) (w + 2) 0) (addT.at_ [w + 2, 1, 0, out + 2]))))
  | mul a b, d, w, out => bex w (bex (w + 1) (and (valF a (d + 2) (w + 2) 1)
      (and (valF b (d + 2) (w + 2) 0) (mulT.at_ [w + 2, 1, 0, out + 2]))))
  | pow a b, d, w, out => bex w (bex (w + 1) (and (valF a (d + 2) (w + 2) 1)
      (and (valF b (d + 2) (w + 2) 0) (powT.at_ [w + 2, 1, 0, out + 2]))))
  | pair a b, d, w, out => bex w (bex (w + 1) (and (valF a (d + 2) (w + 2) 1)
      (and (valF b (d + 2) (w + 2) 0) (pairT.at_ [w + 2, 1, 0, out + 2]))))

@[simp] theorem envCons_add_two (x y : ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) (n : ℕ) :
    envCons y (envCons x ρ) (n + 2) = ρ n := rfl

theorem add_succ_succ (i d : ℕ) : i + (d + 1) = i + d + 1 := rfl
theorem add_succ_succ2 (i d : ℕ) : i + (d + 2) = i + d + 1 + 1 := rfl

/-- **Terms inside every transitive model.** -/
theorem valF_iff {T : Set ZFSet.{u}} [TransitiveModel T] (e : ATm) :
    ∀ (d w out : ℕ) (ρ : ℕ → ZFSet.{u}) (ν : ℕ → ℕ), ρ w = ZFSet.omega →
      (∀ i ∈ e.vs, ρ (i + d) = zfNat (ν i)) →
      ((valF e d w out).eval T ρ ↔ ρ out = zfNat (e.ev ν)) := by
  induction e with
  | var i =>
    intro d w out ρ ν _ hv
    simp only [valF, ev, UF.eval_eq, hv i (by simp [vs])]
  | zero =>
    intro d w out ρ ν _ _
    simp only [valF, ev, UF.eval_isEmpty]
    rfl
  | succ a ih =>
    intro d w out ρ ν hw hv
    simp only [valF, ev, UF.eval_bex, UF.eval_and, UF.eval_isSucc, envCons_zero, envCons_succ]
    have key : ∀ x, (valF a (d + 1) (w + 1) 0).eval T (envCons x ρ) ↔ x = zfNat (a.ev ν) :=
      fun x => ih _ _ _ _ ν (by simpa using hw) fun i hi => by
        rw [add_succ_succ, envCons_succ]; exact hv i (by simpa [vs] using hi)
    simp only [key, hw]
    constructor
    · rintro ⟨_, -, rfl, h⟩
      exact h
    · intro h
      exact ⟨_, zfNat_mem_omega _, rfl, h⟩
  | add a b iha ihb | mul a b iha ihb | pow a b iha ihb | pair a b iha ihb =>
    intro d w out ρ ν hw hv
    simp only [valF, ev, UF.eval_bex, UF.eval_and, UF.eval_at, envCons_zero, envCons_succ]
    have ka : ∀ x y, (valF a (d + 2) (w + 2) 1).eval T (envCons y (envCons x ρ)) ↔
        x = zfNat (a.ev ν) := fun x y => iha _ _ _ _ ν (by simpa using hw) fun i hi => by
      rw [add_succ_succ2, envCons_succ, envCons_succ]; exact hv i (by simp [vs, hi])
    have kb : ∀ x y, (valF b (d + 2) (w + 2) 0).eval T (envCons y (envCons x ρ)) ↔
        y = zfNat (b.ev ν) := fun x y => ihb _ _ _ _ ν (by simpa using hw) fun i hi => by
      rw [add_succ_succ2, envCons_succ, envCons_succ]; exact hv i (by simp [vs, hi])
    simp only [ka, kb, hw]
    constructor
    · rintro ⟨_, -, _, -, rfl, rfl, h⟩
      first
        | rw [addT_iff _ (a := ev ν a) (n := ev ν b) (by simp only [List.getD_cons_zero, envCons_add_two, hw])
          (by simp) (by simp)] at h
        | rw [mulT_iff _ (a := ev ν a) (n := ev ν b) (by simp only [List.getD_cons_zero, envCons_add_two, hw])
          (by simp) (by simp)] at h
        | rw [powT_iff _ (a := ev ν a) (n := ev ν b) (by simp only [List.getD_cons_zero, envCons_add_two, hw])
          (by simp) (by simp)] at h
        | rw [pairT_iff _ (a := ev ν a) (b := ev ν b) (by simp only [List.getD_cons_zero, envCons_add_two, hw])
          (by simp) (by simp)] at h
      simpa only [List.getD_cons_zero, List.getD_cons_succ, envCons_add_two] using h
    · intro h
      refine ⟨_, zfNat_mem_omega _, _, zfNat_mem_omega _, rfl, rfl, ?_⟩
      first
        | rw [addT_iff _ (a := ev ν a) (n := ev ν b) (by simp only [List.getD_cons_zero, envCons_add_two, hw])
          (by simp) (by simp)]
        | rw [mulT_iff _ (a := ev ν a) (n := ev ν b) (by simp only [List.getD_cons_zero, envCons_add_two, hw])
          (by simp) (by simp)]
        | rw [powT_iff _ (a := ev ν a) (n := ev ν b) (by simp only [List.getD_cons_zero, envCons_add_two, hw])
          (by simp) (by simp)]
        | rw [pairT_iff _ (a := ev ν a) (b := ev ν b) (by simp only [List.getD_cons_zero, envCons_add_two, hw])
          (by simp) (by simp)]
      simpa only [List.getD_cons_zero, List.getD_cons_succ, envCons_add_two] using h

end ATm

open ATm

/-- `a < b` for terms; `ω` at index `w`. -/
def ltF (a b : ATm) (w : ℕ) : UF :=
  bex w (bex (w + 1) (and (valF a 2 (w + 2) 1) (and (valF b 2 (w + 2) 0) (mem 1 0))))

/-- `a = b` for terms. -/
def eqF (a b : ATm) (w : ℕ) : UF :=
  bex w (bex (w + 1) (and (valF a 2 (w + 2) 1) (and (valF b 2 (w + 2) 0) (UF.eq 1 0))))

/-- `a ≤ b` for terms. -/
def leF (a b : ATm) (w : ℕ) : UF := or (ltF a b w) (eqF a b w)

section Compare

variable {T : Set ZFSet.{u}} [TransitiveModel T]

theorem cmp_aux (a b : ATm) (w : ℕ) (ρ : ℕ → ZFSet.{u}) (ν : ℕ → ℕ) (hw : ρ w = ZFSet.omega)
    (hv : ∀ i ∈ a.vs ++ b.vs, ρ i = zfNat (ν i)) (R : ZFSet.{u} → ZFSet.{u} → Prop) :
    (∃ x ∈ ρ w, ∃ y ∈ ρ w, (valF a 2 (w + 2) 1).eval T (envCons y (envCons x ρ)) ∧
      (valF b 2 (w + 2) 0).eval T (envCons y (envCons x ρ)) ∧ R x y) ↔
      R (zfNat (a.ev ν)) (zfNat (b.ev ν)) := by
  have ka : ∀ x y, (valF a 2 (w + 2) 1).eval T (envCons y (envCons x ρ)) ↔
      x = zfNat (a.ev ν) := fun x y => valF_iff a _ _ _ _ ν (by simpa using hw) fun i hi => by
    rw [show i + 2 = i + 1 + 1 from rfl, envCons_succ, envCons_succ]
    exact hv i (by simp [hi])
  have kb : ∀ x y, (valF b 2 (w + 2) 0).eval T (envCons y (envCons x ρ)) ↔
      y = zfNat (b.ev ν) := fun x y => valF_iff b _ _ _ _ ν (by simpa using hw) fun i hi => by
    rw [show i + 2 = i + 1 + 1 from rfl, envCons_succ, envCons_succ]
    exact hv i (by simp [hi])
  simp only [ka, kb, hw]
  constructor
  · rintro ⟨_, -, _, -, rfl, rfl, h⟩
    exact h
  · intro h
    exact ⟨_, zfNat_mem_omega _, _, zfNat_mem_omega _, rfl, rfl, h⟩

theorem ltF_iff (a b : ATm) (w : ℕ) (ρ : ℕ → ZFSet.{u}) (ν : ℕ → ℕ) (hw : ρ w = ZFSet.omega)
    (hv : ∀ i ∈ a.vs ++ b.vs, ρ i = zfNat (ν i)) :
    (ltF a b w).eval T ρ ↔ a.ev ν < b.ev ν := by
  simp only [ltF, UF.eval_bex, UF.eval_and, UF.eval_mem, envCons_zero, envCons_succ]
  rw [cmp_aux a b w ρ ν hw hv (fun x y => x ∈ y), zfNat_mem_iff]

theorem eqF_iff (a b : ATm) (w : ℕ) (ρ : ℕ → ZFSet.{u}) (ν : ℕ → ℕ) (hw : ρ w = ZFSet.omega)
    (hv : ∀ i ∈ a.vs ++ b.vs, ρ i = zfNat (ν i)) :
    (eqF a b w).eval T ρ ↔ a.ev ν = b.ev ν := by
  simp only [eqF, UF.eval_bex, UF.eval_and, UF.eval_eq, envCons_zero, envCons_succ]
  rw [cmp_aux a b w ρ ν hw hv (fun x y => x = y)]
  exact zfNat_injective.eq_iff

theorem leF_iff (a b : ATm) (w : ℕ) (ρ : ℕ → ZFSet.{u}) (ν : ℕ → ℕ) (hw : ρ w = ZFSet.omega)
    (hv : ∀ i ∈ a.vs ++ b.vs, ρ i = zfNat (ν i)) :
    (leF a b w).eval T ρ ↔ a.ev ν ≤ b.ev ν := by
  rw [leF, UF.eval_or, ltF_iff a b w ρ ν hw hv, eqF_iff a b w ρ ν hw hv]
  omega

end Compare

/-! ## Counting -/

/-- The renaming that puts variable `0` at index `i` and the context, at depth `d`, behind. -/
def plug (i d : ℕ) : ℕ → ℕ
  | 0 => i
  | v + 1 => v + d

/-- The number of `i < n` with `P i`. -/
def cnt (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℕ := ((Finset.range n).filter P).card

theorem cnt_succ (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    cnt P (n + 1) = cnt P n + if P n then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- `m` is the number of `i < N` satisfying `P`, where `P` has the counted variable at `0` and
the context behind it; `ω` at index `w`. -/
def countF (P : UF) (w N m : ℕ) : UF :=
  ex (and
    (ball 0 (bex (w + 2) (bex (w + 3) (and (isPair 1 0 2)
      (or (and (isEmpty 1) (isEmpty 0))
        (bex (w + 4) (bex (w + 5) (and (isSucc 1 3) (and (pmemT.at_ [1, 0, 5])
          (or (and (P.rename (plug 1 6)) (isSucc 0 2))
            (and (not (P.rename (plug 1 6))) (UF.eq 2 0))))))))))))
    (pmemT.at_ [N + 1, m + 1, 0]))

theorem env6_comp_plug (a b c d e f : ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    envCons a (envCons b (envCons c (envCons d (envCons e (envCons f ρ))))) ∘ plug 1 6 =
      envCons b ρ := by
  funext v
  cases v <;> rfl

/-- **Counting inside every transitive model.** -/
theorem countF_iff {T : Set ZFSet.{u}} [TransitiveModel T] (P : UF) (Q : ℕ → Prop)
    [DecidablePred Q] (w N m : ℕ) (ρ : ℕ → ZFSet.{u}) {n : ℕ}
    (hP : ∀ i, P.eval T (envCons (zfNat i) ρ) ↔ Q i) (hw : ρ w = ZFSet.omega)
    (hN : ρ N = zfNat n) : (countF P w N m).eval T ρ ↔ ρ m = zfNat (cnt Q n) := by
  simp only [countF]
  uf_simp
  simp only [UF.eval_rename, env6_comp_plug, pmemT_iff, List.getD_cons_zero,
    List.getD_cons_succ, envCons_zero, envCons_succ, envCons_add_two, hw, hN]
  constructor
  · rintro ⟨h, -, hJ, hmem⟩
    have key : ∀ i (c : ZFSet.{u}), ZFSet.pair (zfNat i) c ∈ h → c = zfNat (cnt Q i) := by
      intro i
      induction i with
      | zero =>
        intro c hc
        obtain ⟨i', hi', c', hc', he, hcase⟩ := hJ _ hc
        obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp he
        rcases hcase with ⟨-, hc0⟩ | ⟨p, hp, -, -, hsucc, -⟩
        · rw [h2, hc0]
          rfl
        · rw [← h1] at hsucc
          exact absurd ((insert_self_eq_zfNat_iff hp).mp hsucc.symm) (by simp)
      | succ i ih =>
        intro c hc
        obtain ⟨i', hi', c', hc', he, hcase⟩ := hJ _ hc
        obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp he
        rcases hcase with ⟨hempty, -⟩ | ⟨p, hp, q, hq, hsucc, hmem', hstep⟩
        · rw [← h1, zfNat_eq_empty_iff] at hempty
          exact absurd hempty (Nat.succ_ne_zero i)
        · rw [← h1] at hsucc
          obtain ⟨k, hk, rfl⟩ := (insert_self_eq_zfNat_iff hp).mp hsucc.symm
          obtain rfl : i = k := by omega
          have hq' := ih q hmem'
          rw [hP] at hstep
          rw [h2, cnt_succ]
          rcases hstep with ⟨hQ, hc⟩ | ⟨hQ, hc⟩
          · rw [hc, hq']
            simp only [hQ, ↓reduceIte]
            rfl
          · rw [hc, hq']
            simp only [hQ, ↓reduceIte, Nat.add_zero]
    exact key n _ hmem
  · intro hm
    let pr : ℕ → ZFSet.{u} := fun i => ZFSet.pair (zfNat i) (zfNat (cnt Q i))
    refine ⟨finZ ((List.range (n + 1)).map pr), finZ_mem ?_, ?_, ?_⟩
    · simp only [List.mem_map]
      rintro _ ⟨i, -, rfl⟩
      exact TransitiveModel.pair_mem (zfNat_mem_model i) (zfNat_mem_model _)
    · intro e he
      simp only [mem_finZ, List.mem_map, List.mem_range] at he
      obtain ⟨i, hi, rfl⟩ := he
      refine ⟨zfNat i, zfNat_mem_omega i, zfNat (cnt Q i), zfNat_mem_omega _, rfl, ?_⟩
      cases i with
      | zero => exact Or.inl ⟨rfl, rfl⟩
      | succ k =>
        refine Or.inr ⟨zfNat k, zfNat_mem_omega k, zfNat (cnt Q k), zfNat_mem_omega _, rfl,
          ?_, ?_⟩
        · simp only [mem_finZ, List.mem_map, List.mem_range]
          exact ⟨k, by omega, rfl⟩
        · rw [hP, cnt_succ]
          by_cases hQ : Q k
          · exact Or.inl ⟨hQ, by simp only [hQ, ↓reduceIte]; rfl⟩
          · exact Or.inr ⟨hQ, by simp only [hQ, ↓reduceIte, Nat.add_zero]⟩
    · simp only [mem_finZ, List.mem_map, List.mem_range]
      exact ⟨n, by omega, by rw [hm]⟩

/-! ## Numerals of members of `ω` -/

/-- The number named by a member of `ω` (`0` elsewhere). -/
noncomputable def natOf (x : ZFSet.{u}) : ℕ := by
  classical exact if h : ∃ n, x = zfNat n then h.choose else 0

@[simp] theorem natOf_zfNat (n : ℕ) : natOf (zfNat.{u} n) = n := by
  unfold natOf
  split
  · next h => exact (zfNat_injective h.choose_spec).symm
  · next h => exact absurd ⟨n, rfl⟩ h

theorem zfNat_natOf {x : ZFSet.{u}} (h : x ∈ ZFSet.omega) : zfNat (natOf x) = x := by
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp h
  rw [natOf_zfNat]

end ForcingToolkit.CTM
