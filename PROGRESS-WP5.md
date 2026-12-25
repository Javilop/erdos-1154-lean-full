# WP5 progress: the definability layer (table lemma inside a CTM)

Design: [`core/E1154/CTM/DEFINABILITY-DESIGN.md`](core/E1154/CTM/DEFINABILITY-DESIGN.md) (WP3).
Target (**done**): `tableLemmaIn : TableLemmaIn (codingIn N)` for every transitive model `N`
(`core/E1154/CTM/AssemblyStubs.lean`, frozen v1 at 88dbeb6).

## Architecture

Two layers, so that most proofs compile locally:

1. **Coded mirror, core side** (`core/E1154/CTM/*.lean`, Mathlib + core only; Lean 4.36 now,
   4.37 after WP1's port). Every object of the run is described by a function of hereditarily
   finite codes (moves `Nat.pair (ι i) k`, options `∑ 2^i`, assignments as finite sets of pairs)
   and of the row codes of the tables. Correctness theorems relate these functions to core's
   definitions (`avoidWin`, `thin`, `Exc`, `Tstar`, `finalT`). Nothing that has to be definable
   uses `Classical.choose`.
2. **Definability, TBE side** (`ctm/E1154/CTM/Definable/*.lean`, Lean 4.37.0-rc1, CI only).
   Each coded function is definable over a transitive model `N` (FilterMiller `DefinablePred`,
   `Term`, `STerm`, `rdef`), uniformly in the varying state of the run and in the parameter `y`.
   The run is chosen inside `N` by `exists_sequence_of_definable` (TBE `Internal/DependentChoice`).
   Generic pieces use the namespace `ForcingToolkit.CTM`, so that they can move to the toolkit
   unchanged.

## Representation

- Index: `ι : I ↪ ℕ`; its range and the pulled-back order are in `reals N`.
- Tables: the complete row code `{(code μ, a, F) | ∀ x ⊇ a, codes of T.offer μ x = F}`. It is
  canonical (no choice), and the essential dependency sets are definable from it.
  Readings are coded the same way, digit by digit.
- Reals: WP1's `realCode` (dyadic lower cuts); `planeCode y = pair (realCode y.1) (realCode y.2)`.

## Status

All core-side files compile locally (Lean 4.36, Mathlib cache) with no `sorry` and standard
axioms; core CI builds them through the `E1154.+` globs.

| Piece | File | State |
|---|---|---|
| Finite games: value, finite certificates, simulation | `FinGame.lean` | done |
| Uniformly arithmetical relations in oracles (`Arith`, `ArithOn`, tactic `arith`) | `Arith.lean` | done |
| Arithmetical finite games (value through certificate lists) | `ArithGame.lean` | done |
| Codes of options and families (`fdec`, `gdec`, `wd` arithmetical) | `FinCode.lean` | done |
| Row codes of tables and readings; lookups | `RowCode.lean` | done |
| Game of one group on codes; simulation theorem against `avoidWin` | `CodedGame.lean` | done |
| Linear inequalities through dyadic cuts | `CutArith.lean` | done |
| Hit test on codes (`hitC`, `termC`), arithmetical, equal to `HitTest` / `term` | `CodedTest.lean` | done |
| Coded closure `U` (essential deps from row codes, index order oracle), `AvoidStart` | `CodedClosure.lean` | done |
| Row code of a thinning, arithmetical (`thinRowC_iff`, `arith_thinRowC`) | `CodedThin.lean` | done |
| Nonempty polygons through dyadic points (compactness) | `DyadicPoly.lean` | done |
| `Exc`, marks, survivors on codes (`excC_iff`, `arith_excC`); list oracles `7`, `8` | `CodedExc.lean` | done |
| Parametric substitution of oracles (`ArithOn.substP`) | `ArithSubst.lean` | done |
| Packed state code `stCode`; success test `sucC_iff`, next state `nextC_iff`, initial state `initC_iff`, all arithmetical | `CodedStep.lean` | done |
| Eventual values on codes: final state `sfin = ⟨Tstar, Lfin⟩` as the eventual section of the run code (`evS_runCode`, `arith_evS`); `excCode` on codes (`excCodeC_iff`, `arith_excCodeC`) | `CodedFinal.lean` | done |
| Numeric data primitive recursive for rational `C`, `t`, `d` (`exists_excData`) | `ExcDataPrim.lean` | done (WP3) |
| Row code of the final tables, arithmetical (`finalRowC_iff`, `arith_finalRowC`) | `CodedFinalT.lean` | done (WP3) |
| Bridge `Arith → DefinablePred`, `Real N` (WP1: `arith_definable`, `arith_real`) | `ctm/E1154/CTM/Definable/ArithBridge.lean` | done (WP1) |
| Step relation definable over `N` (`definable_relZ`); selector in `N` (`exists_selFn`, `selOf_mem`); the run as a sequence of `N` (`exists_run_seq`); the run code is a real (`real_runCode`) | `ctm/E1154/CTM/Definable/RunIn.lean` | done (CTM CI green) |
| Final state, `Tstar` and `excCode` in `N` (`real_sfin`, `real_Tstar`, `planeCodeIn_excCode`) | `ctm/E1154/CTM/Definable/FinalIn.lean` | done (CTM CI green) |
| `codingIn N : Coding` | `ctm/E1154/CTM/Definable/CodingIn.lean` | done (WP3) |
| **`tableLemmaIn N : TableLemmaIn (codingIn N)`** for every transitive model `N` (and `tableLemmaIn_ctm` for `consistentWithZFC_of_parts`); `finalTIn` from `arith_finalRowC` | `ctm/E1154/CTM/Definable/TableLemmaIn.lean` | **done** (CTM CI green, standard axioms, `ci/AxiomsWP5.lean`) |

Files without a directory are in `core/E1154/CTM/`.

## Oracle conventions

`0` row code of the tables; `1` digit code; `2`, `3` dyadic cuts of the parameter `y`
(`IsCutCode`); `4` line graph (`⟪n, ⟪ia, ib⟫⟫ ↦ ia - ib ∈ c n`); `5` order of `I` pulled back
along `ι`; `6` range of `ι`; `7`, `8` cuts of the coordinates of the list `L` of previous
parameters (section `{n | ⟪i, n⟫ ∈ O 7}` is the cut of `L[i].1`).

## Plan for the rest (done items kept for reference)

1. `CodedClosure`: `ν ∈ deps T μ` is Σ1 in the row code (two functional pieces that differ only
   at `ν` and determine different offers). From it, `cl T (Sl ℓ)` as a sorted list of move codes
   is arithmetical in the row codes and the order oracle of `ι`.
2. Thinning: the row code of `thin T ℓ y` is arithmetical in the row code of `T`, the digit
   code, the cuts of `y` and the line graph. It quantifies over pieces on `before T ℓ μ`, and
   the coded game decides `AW` and `phi` (`codedGame_win_iff`).
3. `Cond`, `Exc` and marks: rational data (`C`, `t`, `d` are rational in `TableLemmaIn`).
4. Internal run (done): the state at time `t` is a real of `N` (packed code `stCode`). One
   step is a definable relation, and `exists_sequence_of_definable` picks the sequence in `N`.
   The selector is `selOf N F` for a selector `F ∈ N` on the subsets of `codeSet2 Y` in `N`
   (TBE `exists_selector_of_definable`), so the ambient run is the internal one.
5. Eventual values (done): the final state code is the eventual section of the run code;
   `excCode` is a plane code of `N`. The `finalT` row code is WP3's `CodedFinalT`, and
   `tableLemmaIn` follows from `Setup.explicit` (done).

## Dependencies

- WP1: refactored core (essential `deps`/`digitDeps`, least-code Game choices with
  `fcode`/`gcode`, `Setup.sel`, relative `hYd`); port of core to 4.37 (`E1154Core`);
  `ctm/E1154/CTM/Reals.lean` (`realCode`, `definable_linear_le`).
- WP3: `Coding`, `TableLemmaIn` (`AssemblyStubs.lean`); Lemma C (`AssemblyRows.lean`).
