# Erdős Problem #1154: Lean 4 formalisation (conditional form)

Lean 4.36.0, Mathlib `v4.36.0` (`fc4f59e`). Apache-2.0.

## What is proved

`core/E1154/Main.lean`:

```lean
theorem erdos1154_conditional (V : Stages) (rw : RenWang) (tail : V.TailPrinciple)
    (refl : V.Reflection) :
    (∀ R : Subring ℝ, dimH (R : Set ℝ) = 0 ∨ dimH (R : Set ℝ) = 1) ∧
    (∀ F : Subfield ℝ, dimH (F : Set ℝ) = 0 ∨ dimH (F : Set ℝ) = 1) ∧
    (¬ ∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ R : Subring ℝ, dimH (R : Set ℝ) = a) ∧
    (¬ ∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ F : Subfield ℝ, dimH (F : Set ℝ) = a)
```

and, with no hypotheses at all, `E1154.tableLemma : TableLemma`, the
combinatorial core of the argument (Theorem 6, the table lemma: the finite
game, restarts, the epoch and batch bounds, stabilisation, simultaneous
avoidance, the two-hit bound Lemma 5 and all tower estimates).

```
'E1154.tableLemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'E1154.erdos1154_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit` or `axiom` declaration appears in the sources. The named
hypotheses are ordinary theorem arguments. `leanchecker --fresh E1154.Main`
(fresh kernel replay of the module and all imports, Mathlib included) passes.

## The named hypotheses

| Hypothesis | Content | Status |
|---|---|---|
| `RenWang` (`PlanarEstimate`) | Furstenberg-set estimate in the plane, slope–intercept chart | K. Ren, H. Wang, arXiv:2308.08819v3, Thm 1.1; valid for arbitrary sets by Héra–Shmerkin–Yavicoli, Rev. Mat. Iberoam. 38 (2022), Lemma 3.3. A published theorem; not formalised anywhere we know of |
| `Stages.TailPrinciple` | `TableLemma → V.Trap`; now that `tableLemma` is proved it is equivalent to `V.Trap` (Proposition 10 at every stage) | forcing transfer (fusion, reading reals, thinning, freezing) |
| `Stages.Reflection` | Lemma 12: closure of a stage under a given map of codes | ℵ₂-c.c. of the countable-support iteration of length ω₂ over CH |

## Why `TailPrinciple` and `Reflection` cannot be Lean theorems

`TailPrinciple` and `Reflection` are statements about Mathlib's real numbers
`ℝ` (through the structure `Stages`). By `erdos1154_conditional`, together with
`RenWang`, they imply that every subring of `ℝ` has Hausdorff dimension 0 or 1.
That dichotomy is false under the continuum hypothesis: under CH there are
subfields of `ℝ` of every dimension in `[0,1]` (R. D. Mauldin, *Subfields of ℝ
with arbitrary Hausdorff dimension*, Math. Proc. Cambridge Philos. Soc. 161
(2016); a sorry-free Lean proof of this CH half is
`Erdos1154.erdos_1154.variants.continuumHypothesis_field` in
[ChironTheCentaur/formal-conjectures-proofs](https://github.com/ChironTheCentaur/formal-conjectures-proofs)
at commit `3ebbe22`, file `FormalConjecturesProofs/Erdos1154HausdorffDimFC.lean`,
the Palomar registry entry).
Lean and Mathlib cannot refute CH. So no Lean proof of `TailPrinciple ∧
Reflection` can exist, from any library. They are the forcing part of the
argument, stated for the model in which the theorem is meant to hold.

The full formal route is a relative-consistency theorem: from a countable
transitive model of ZFC + CH, build a cardinal-preserving generic extension
in which the dichotomy holds (Con(ZFC) ⇒ Con(ZFC + dichotomy)). This needs a
forcing library with internal models. The candidate base is
[DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example)
at commit `bc1c08a364f3d55beca7e2b637ebbd1035ff1ab9` (Apache-2.0, Lean
4.37.0-rc1): countable transitive models over Mathlib's `ZFSet`,
countable-support proper iterations with Shelah's preservation theorem, the
ℵ₂-chain condition over CH, `𝔠 ≤ ℵ₂`, and finite-norm/creature forcings. The
plan, with work packages and estimates, is in
[`INTERNAL-MODEL-PLAN.md`](INTERNAL-MODEL-PLAN.md). Ren–Wang would stay a
named hypothesis in that route too.

## Layout

| Path | Content |
|---|---|
| `core/` | The development (23 modules, Mathlib only). `Dimension`, `FiniteCore`, `Arena`, `Batch`, `Epoch`, `Restart` come unchanged from the paper's Lean companion; the other 17 modules were written for this formalisation |
| `core/ci/check.sh` | build, no `sorry`/`admit`/`axiom`, axiom check of the two main theorems, `leanchecker --fresh` |
| `bridge/` | Smoke build of `core` next to EgoFakeFantasy/InfinitaryCombinatorics pinned at `eea0fcdd451ca92872409ec69bb4d41f6d5fe119` (same Lean and Mathlib), checking the iteration API names. It proves nothing new |
| `ci/install-lean.sh` | official Lean 4.36.0 release, checksum pinned |
| `.github/workflows/check.yml` | both jobs on `ubuntu-24.04`, official actions pinned to commit SHAs, `contents: read` only, no secrets |

The generic dyadic-code part of `core/E1154/Codes.lean` (Hausdorff dimension
through dyadic codes) has also been extracted, without paper-specific names, into
[Javilop/lean-forcing-toolkit](https://github.com/Javilop/lean-forcing-toolkit),
package `ForcingToolkit/CTM`, module `ForcingToolkitCTM.Hausdorff.DyadicCode`
(Lean 4.37.0-rc1, the toolchain of the internal-model route). There the upper bound
is derived from the existing Hausdorff–Cantelli lemma of
google-deepmind/formal-papers-2023 instead of being re-proved. `core` stays on
Lean 4.36.0 with its own copy until it is ported to 4.37 (work package WP1 of
the plan). It will then depend on the toolkit, pinned to a commit.

## Main files

| File | Content |
|---|---|
| `Codes.lean` | Hausdorff dimension through dyadic codes (both directions); slalom sets have dimension 0 |
| `Tables.lean`, `Norm.lean` | tables, legal paths, readings, the norm relative to the word universe, the statement `TableLemma` |
| `Game.lean`, `Closure.lean` | the finite game and its dependency closures |
| `Setup.lean`, `Tests.lean`, `Process.lean`, `Marking.lean` | constants, tests, thinning, restarts, marking |
| `Epoch2.lean`, `EpochBound.lean`, `Final.lean`, `Assembly.lean` | epoch and batch bounds, stabilisation, simultaneous avoidance, the conclusion |
| `Geometry.lean` | Lemma 5, the two-hit bound |
| `Numbers.lean` | tower estimates and `tableLemma` |
| `Model.lean`, `Main.lean` | the stage structure, the hypotheses, and `erdos1154_conditional` |

## Reproduce

```
cd core
lake exe cache get
lake build
lake env lean E1154/Main.lean          # prints the two axiom lines
LEAN_PATH="$(lake env printenv LEAN_PATH)" leanchecker --fresh E1154.Main
```
