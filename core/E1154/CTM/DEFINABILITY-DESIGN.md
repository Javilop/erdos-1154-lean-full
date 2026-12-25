# Design of the definability layer (WP5): the table lemma inside `N_θ`

Status: design, by WP3, 25 Dec 2026. Base: `DRMacIver/topology-by-example@bc1c08a` (TBE).
The consumer is WP3 (Proposition `tail`, S16). The core API this layer relies on is the core refactor (3a) done by WP1.

## 1. What has to be proved, and why

Proposition `tail` applies Theorem 6 inside `N_θ = M[G_θ]`, to the frozen tail tables of a counterexample. The
thinning `T'` and the parameter `y` it returns must be **elements of `N_θ`**. `T'` becomes a `P_θ`-name, and
Lemma `thin` (WP2) turns it into a condition of `P_δ`.

The ambient `E1154.tableLemma` does not give this:

- In the ambient universe, `Y ∈ N_θ` is countable (`dimH Y = 0`), so the hypothesis of `TableLemma` fails.
- Its witnesses are built with `Classical.choose`:
  - `Process.pick` chooses the restart parameters from `Y`;
  - `Closure.deps` and `Tests.digitDeps` choose dependency sets;
  - the `Game.lean` rules choose options and requirements.
  Nothing puts `excCode`, `run`, `Tstar` or `finalT` in `N_θ`.
- `Y` is used twice: in the restart process (`Cond`: `∃ y ∈ Y …`) and once at the end (`Y ⊄ limsup excCode`).
  One code in `N_θ` is not enough. The whole run must be definable in `N_θ`.

**The deliverable** is the theorem `tableLemmaIn` (§6): every transitive model `N` satisfies `TableLemmaIn N`.
- The **conclusion** about paths stays **ambient**: every ambient legal path of `T'` fails the hit test.
  - It covers the paths of every model, because the elements of `N` are ambient sets.
  - So no "∀ paths in `N`" statement has to be transferred.
- The only **internal** facts are:
  - `T'` is coded in `N`;
  - `y ∈ Y`;
  - the dimension hypothesis is relative to the plane codes of `N`.

## 2. Representation (agreed with WP5)

- **Index type.** Any `I` with `[LinearOrder I] [WellFoundedLT I]`, together with `ι : I ↪ ℕ`. The range of `ι` and the pulled-back order are in `PartitionTight.reals N`. Moves are `I × ℕ`, coded through `ι`.
- **Tables.** After the refactor, `deps T μ` is the set of *essential* coordinates (`mem_deps_iff`).
  - The **row code** of `T` is the set of codes of the triples `(ι-move μ, assignment on deps T μ, offered family)`.
  - `TablesIn N T :⇔ rowCode T ∈ reals N`. It is canonical: it involves no choice.
  - `Reading` gets the same treatment, through `digitDeps` with `mem_digitDeps_iff`.
- **Reals.** We use WP1's coding: binary digits, `RealIn N`, and pairs.
  - `C`, `t`, `d` are rationals, so `q = 1 + (d-2t)/(16t)` is rational.
  - The hit test `|u·x_m + v − z| ≤ (C+1)/2^m` then has rational `x_m`, `z` and bound, so it is a `Π⁰₁` condition on the digit codes of `u, v`.
- **Codes.** `LineCode`/`PlaneCode` are sequences of finite sets of dyadic cells, coded by reals, through WP1's `LineCodeIn`/`PlaneCodeIn`.
- **The parameter set.** `Y` is a `ZFSet` in `N` of codes of pairs, and `Y_V` is the set of decoded pairs.

## 3. Two engines, one non-arithmetical step

| Step | Engine (TBE @bc1c08a) | Complexity |
|---|---|---|
| legality of finite assignments; `avoidWin` on `U T ℓ = cl T (Sl ℓ)`; `thinOffer`; `Mark`/`surv`/`subs`/`Exc` | `PartitionTight.Ar`/`arith`, `arithClosed_reals` (`PartitionTight/Uniform.lean:67`) | primitive recursive in the row codes, plus the `Π⁰₁` hit test |
| `HitTest`, `term ℓ y` | same | `Π⁰₁` in the codes of `y`, `c` |
| `Cond ℓ0 s t` / `pick` predicate `spec(H,k,y)` | `Ar`, uniformly in the two reals `(H, y)` (WP5's `UAr`) | arithmetical |
| **the run** (restart history `H_t`) | `exists_sequence_of_definable` (`Internal/DependentChoice.lean:45`), or `FilterMiller.exists_seq_nat` + `DefinablePred`/`rdef`/`zfdef`; the step picks from `Y_N` | definable over `N` from `(codes, Y)`, **not** arithmetical |
| `Tstar`, `Lfin` (eventual values, via `Tstar_offer_eq_iff`) | `Ar` | `Σ⁰₂` in the code of the run |
| `excCode` | `Ar` | arithmetical in `Lfin` and the data |
| `finalT (Tstar …) ℓ1 y` | `Ar` | arithmetical in `Tstar`, `y`; `ℓ1 ∈ ℕ` |

- **Selector.** WP1's `Setup.sel` field. Instantiate it by the step relation chosen in `N`:
  - either the sequence from internal dependent choice, with `sel` defined from it;
  - or the least element under an enumeration `f ∈ N` of `Y` (`TransitiveModel.choice`).
- **Constants.** `ℓ0`, `Krate`, `k0`, `N1`, `ℓ1` are natural numbers and need no definability.

## 4. Where Lemma C enters (WP3, `core/E1154/CTM/AssemblyRows.lean`)

`LegalOn T V z := ∀ μ ∈ V, z μ ∈ T.offer μ z`.

- **`rows_iff_paths`.** Suppose a property `Φ` of paths is determined by a finite set `s` of moves. Then there is a legal path with `Φ` iff there is an assignment that is legal on `cl T s` and has `Φ`.
  - Restricting a path gives one direction.
  - `Arena.extend` together with `cl_closed` gives the other.
- **`finite_rows`.** Restricted to `V`, the assignments legal on `V` form a finite set.
- **Instances:**
  - `HitTest` in bucket `j`, determined by the digit moves below `prec j`;
  - `AvoidWords` at level `k`;
  - `Rate` at a move.

Uses:
- **(a) Hypotheses of the tail tables** (rate, avoidance). They come from statements forced about the generic path. Every legal row can be forced (WP2, "legal histories"). The rows reduce the ambient `∀ legal path` to `∀ legal row`.
- **(b) Definability of the dense set** in Proposition `tail`. "Every legal path of `T'` fails the test from bucket `m₀` on" is equivalent to "no legal row on `T_m` passes, for every `m ≥ m₀`". That statement is arithmetical in the row codes, so its forcing relation is definable (TBE `ForcesInHTheta`, truth lemma).
- **(c) WP5.** `AW`/`avoidWin` is already a finite game on `U T ℓ`. So only `Legal` inside `AvoidStart` needs (a). It is `avoidWin … (fun _ => ∅)` on the finite set `U`, so no path quantifier remains.

## 5. Generic pieces for `Javilop/lean-forcing-toolkit` (`ForcingToolkit/CTM/`)

1. **Row codes of finitely determined functions** on `ι`-coded paths, with `rowCode ∈ reals N` closure under `Ar`.
2. **Internal recursion with a selector:** a sequence of reals whose step picks from a set `Y ∈ N` by a uniformly arithmetical relation has its code in `reals N`.
3. **Eventual values:** if the code of a sequence of reals is in an `ArithClosed` family, so is the code of its eventual value.

Each needs the usual search record (TBE, Mathlib, `gh search code`) in its header.

## 6. Interface consumed by WP3 (stub now in `core/E1154/CTM/AssemblyStubs.lean`)

```lean
/-- Coding predicates from WP1 (reals, codes, sets of pairs) and from WP5 (tables). -/
structure Coding (N : Set ZFSet.{u}) where
  lineCode  : LineCode → Prop
  planeCode : PlaneCode → Prop
  pairs     : Set (ℝ × ℝ) → Prop                         -- Y_V of some Y ∈ N
  tables    : ∀ {I : Type} [LinearOrder I], Tables I → Prop
  reading   : ∀ {I : Type}, Reading I → Prop

/-- Theorem 6 inside `N`: data coded in `N`, dimension relative to the codes of `N`,
    thinning coded in `N`, conclusion about all ambient legal paths. -/
def TableLemmaIn (K : Coding N) : Prop :=
  ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Countable I] (i₀ : I), (∀ i, i₀ ≤ i) →
  ∀ (T : Tables I) (A : Activation T) (R : Reading I), K.tables T → K.reading R →
    Rate T A → AvoidWords T R i₀ →
  ∀ (C t : ℚ), 0 < C → 0 < t → t < 1 →
  ∀ (c : LineCode), K.lineCode c → HasExponent c t →
  ∀ (Y : Set (ℝ × ℝ)), K.pairs Y → Y ⊆ box C →
    (∃ d : ℚ, 2 * t < d ∧ ∀ e : PlaneCode, K.planeCode e → HasExponent e d →
       ¬ Y ⊆ limsupSet cell2 e) →
  ∃ y ∈ Y, ∃ T' : Tables I, K.tables T' ∧ Thinning T T' ∧
    (∃ ε, LittleO ε ∧ LossBound T T' ε) ∧
    ∃ q > (1 : ℝ), ∃ j₁, ∀ x, T'.Legal x → ∀ j ≥ j₁, ¬ HitTest R q C c y x j
```

WP5's final theorem is `tableLemmaIn : ∀ N [TransitiveModel N], TableLemmaIn (coding N)`, with `coding N` built from WP1's and WP5's predicates. WP3 uses `TableLemmaIn` only through a hypothesis named `hTL`, and marks every such use with `-- TODO(WP3): discharged by WP5 tableLemmaIn`.

## 7. Size

- **The run inside `N`** (dependent choice, uniform `spec`): 1.5k–3k lines.
- **Row codes and `Ar` facts** for `thin`, `avoidWin`, `Exc`, `Mark`, `Tstar`, `excCode`, `finalT`: 2k–4k lines.
- **Glue to WP1's real coding:** 0.5k–1k lines.
- **Total:** 4k–8k lines, compiled in CI on 4.37.0-rc1.
