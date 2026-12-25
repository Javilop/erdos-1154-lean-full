# Plan: the internal-model (relative consistency) form of #1154

Status: design note only. No code for this plan exists yet, except the toolkit module `ForcingToolkitCTM.Hausdorff.DyadicCode`.

## 1. Why a different statement

`erdos1154_conditional` concerns Mathlib's `ℝ`. Its hypotheses
`Stages.TailPrinciple` and `Stages.Reflection` imply the dichotomy for `ℝ`,
which fails under CH (Mauldin 2016). Lean cannot refute CH, so these
hypotheses can never be proved. A statement that *can* be proved, with Ren–Wang
as the only hypothesis, is a relative-consistency theorem about countable
transitive models.

## 2. The restated theorem

The work uses the CTM framework of
[DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example)
at commit `bc1c08a364f3d55beca7e2b637ebbd1035ff1ab9`. There a model is
`M : CTM.{u}` with `M.carrier : Set ZFSet.{u}` and `[TransitiveModel M.carrier]`.
A generic extension is `M.extend P hG`. A real of a model `V` is a set
`A : Set ℕ` with `FilterMiller.Real V A`.

Target, in Lean-like form:

```lean
theorem erdos1154_ctm (rw : ∀ N : CTM, RenWangIn N.carrier)
    (M : CTM.{u}) (hCH : CHIn M.carrier) :
    ∃ (P : ForcingPoset M.carrier) (G : Set ZFSet.{u}) (hG : IsGeneric P G),
      let N := (M.extend P hG).carrier
      (∀ n, alephNatIn N n = alephNatIn M.carrier n) ∧        -- cardinals preserved
      ContinuumEqAleph2In N ∧                                  -- 2^ℵ₀ = ℵ₂ in N
      (∀ R ∈ N, IsSubringOfRealsIn N R →
         codeDimIn N R = 0 ∨ codeDimIn N R = 1) ∧              -- ¬(i) in N
      (∀ F ∈ N, IsSubfieldOfRealsIn N F →
         codeDimIn N F = 0 ∨ codeDimIn N F = 1)                -- ¬(ii) in N
```

Its meaning is "Con(ZFC + CH) ⇒ Con(ZFC + 2^ℵ₀ = ℵ₂ + ¬(i) + ¬(ii))", in the
standard CTM form. Since Con(ZFC) ⇒ Con(ZFC + CH), this gives Con(ZFC) ⇒
Con(ZFC + dichotomy). The passage from "there is a CTM of ZFC + CH" to "ZFC + CH
is consistent" is the usual metatheoretic step. The base states its other
consistency results the same way.

- **`codeDimIn N R`** is the infimum of the rationals `b` such that some dyadic
  code `c ∈ N` of exponent `b` covers `R`: every real of `R` lies in the limsup
  set of `c`.
  - Codes are reals.
  - "x lies in the limsup set of c" is an arithmetic relation between the codes
    `x` and `c`, so it is absolute between `N` and the universe.
- **Internal `dimH`.** Inside a model of ZFC, Hausdorff dimension equals
  `codeDim`. That is the content of `ForcingToolkit.DyadicCode.code_of_dimH_lt_*` (toolkit package `ForcingToolkit/CTM`)
  and `dimH_*_code_le`, proved for Mathlib's `ℝ`.
  - Statement §2 uses `codeDim` as the *definition* of internal dimension.
  - Proving the equality inside `N` instead would need internal measure theory,
    which no library has. We do not propose it.
- **`RenWangIn N`** is Ren–Wang (the `PlanarEstimate` hypothesis of `core`)
  relativised to `N`, in code form.
  - It is a ZFC theorem, so it holds in every model, but it is not formalised.
  - It stays a named hypothesis, as in `core`.

## 3. What topology-by-example provides (at `bc1c08a`)

Paths are relative to `lean/TopologyByExample/Forcing/`.

| Need | File | Declarations |
|---|---|---|
| CTMs, transitive models, posets, generic extensions | `Layer002.lean` and the files it imports | `CTM`, `TransitiveModel`, `ForcingPoset`, `IsGeneric`, `CTM.extend` |
| countable-support iteration | `Iteration/CountableSupport.lean` | `CSIterSpec` (l. 4032), `csIterPoset` (l. 4923), `CSIterAllProper` (l. 5711), `CSIterStageIsoFixed` (l. 11434) |
| Shelah's preservation theorem | `Iteration/CountableSupport.lean` | `csIter_shelah_extension` (l. 10143), `csIter_isProper` (l. 10188) |
| ℵ₂-c.c. over CH | `Iteration/CountableSupport.lean` | `csIter_hasAleph2CC_of_ch` (l. 13356) |
| cardinals preserved, `𝔠 ≤ ℵ₂` | `Iteration/Continuum.lean` | `csIter_alephNatIn_eq` (l. 112), `csIter_continuum_le` (l. 118) |
| a real is read at an earlier stage (Lemma 8) | `Iteration/Continuum.lean` | `csIter_exists_stage_containing` (l. 60) |
| CH at the intermediate stages `α < ω₂` | `Iteration/CH.lean` | `CSIterCH.csIter_ch` (l. 75) |
| finite-norm forcing: norm, fusion, properness, reals | `FiniteNorm/Norm.lean`, `Fusion.lean`, `Proper.lean`, `Real.lean`, `Iterand.lean` | `IsFusion`, `limit`, `fkPoset`, `realSet_mem`, `IsUnsplitIterand` |
| creature forcing, slaloms, cov(M) = ℵ₁ | `CreatureQSet/*`, `CreatureModel/Covering.lean` | `CreatureQSet.Avoiding.meagreCoveringEqAleph1In` (l. 124) |

The last row matters for #1154. By J. Yu's observation, any model of the
dichotomy has cov(M) < 𝔠. The base already proves cov(M) = ℵ₁ for iterations
whose iterands avoid slaloms.

## 4. What must be new

1. **Reals and codes inside a model.**
   - The map `Set ℕ → ℝ` (binary expansion).
   - Arithmetic definitions of `+` and `·` on codes, and the fact that they
     agree with Mathlib's `ℝ`.
   - `IsSubringOfRealsIn`, `IsSubfieldOfRealsIn`, and dyadic codes as reals.
   - `codeDimIn`, and its absoluteness for the relation "x lies in the limsup
     set of c".
   - The external facts come from `ForcingToolkit.DyadicCode`.
2. **The #1154 iterand as a `ForcingPoset`.**
   - The poset of §3 of the paper: tables of finite families of words, with the
     norm relative to the 2^{N_k} words.
   - Its fusion and properness, from `FiniteNorm/Fusion.lean` and `Proper.lean`.
   - Membership in `CSIterSpec` (definability, `CSIterStageIsoFixed`).
   - The finite combinatorics (`tableLemma`, about `Finset ℕ` and `ℝ`) is reused
     unchanged: it is a statement about hereditarily finite data and reals, so
     it applies to the codes of the model.
3. **The forcing argument (today `TailPrinciple` and `Reflection`).**
   - Proposition 10 in each `V[G_θ]`: fusion plus `tableLemma` plus Lemmas 8
     and 9, and freezing (Lemma C).
   - Lemma 12 from the ℵ₂-c.c. and closure points.
   - Then the assembly of `core/Model.lean` (Theorem 11, `union_bound`, the
     subring and subfield dichotomy), re-run with `codeDimIn` in place of `dimH`.

## 5. Work packages (aligned with LEAN-PIECES-PLAN v1, steps S1–S20)

The step numbers S1–S20 and the line counts come from the team's pieces plan. In that plan every step is
mapped to an existing declaration (repo@commit:file:decl), or marked new.

| WP | Content | Steps | Destination | New lines | Agent-h |
|---|---|---|---|---|---|
| WP1 Reals and dimension in CTMs | `Real.ofDigits` bridge, absolute `+`/`·` on codes, `IsSubringOfRealsIn`, `IsSubfieldOfRealsIn`, `codeDimIn` and its faithfulness in the ambient universe, the `RenWangIn` statement with its ambient equivalence, and the port of `core` and the toolkit to 4.37.0-rc1/`d747d52` | S10, S11, S12 (first half), port | toolkit `ForcingToolkit/CTM` (generic parts), this repo (port) | 4k–8k | 4–8 |
| WP2 Iterand | the norm forcing as a `ForcingPoset`, definable in every CTM; finite reading, fusion, properness; `CSIterSpec` instance; Sacks-style localization with our norm counts; ℵ₂-c.c.; `𝔠 = ℵ₂` | S3–S8 | this repo | 9k–17k | 6–12 |
| WP3 Forcing assembly | growth inside N from `RenWangIn`; Lemma C; Proposition tail; Theorem union + Lemma reflect; the main dichotomy re-run with `codeDimIn`; the faithful sentence through TBE `Bridge/Basic.lean` (`ConsistentWithZFC`) | S12 (second half), S15–S19 | this repo | 7k–14k | 7–14 |
| WP4 (optional) | internal Mauldin in a CH CTM, which turns consistency into `IndependentOfZFC` | S20, option A | this repo | 3k–6k | 3–6 |

WP1 and WP2 run in parallel after a one-hour interface freeze; WP3 starts on stubs of their interfaces.
Rules for every package:
- Before writing any lemma, search Mathlib, TBE, InfinitaryCombinatorics, YesMetaZFC, PaperLib and GitHub code.
- Import rather than copy. Vendor only for a toolchain mismatch, with attribution and the upstream SHA.
- Generic pieces go to the toolkit; problem-specific pieces stay in this repo.

## 6. Estimate, from measured pace

- **Measured on this repository.** 5,241 own lines and 283 theorems in 1 h 49 min of one agent.
  - That is about 2,900 lines per agent-hour for our own combinatorics, with local compilation.
  - Glue code against a foreign library was measured at about 1,000 lines per hour (#739, layer 1).
- **Total.** WP1–WP3 plus the port come to **20k–42k new lines**:
  - 6k–10k of combinatorics at 2,900 lines/h;
  - the rest is glue at 1,000 lines/h;
  - so **17–38 agent-hours of writing, plus CI cycles**.
  - Wall clock is 6–12 h with three agents on WP1–WP3.
  - WP4 adds 3–6 agent-hours.
- **Main risks.**
  - (a) Proposition tail and Lemma C: absoluteness through the tail has no counterpart in TBE.
  - (b) Whether `CSIterStageIsoFixed` holds for our iterand from definability alone.
  - (c) The first CI build of TBE's large import closure on a release-candidate toolchain. That build decides the turnaround time.
