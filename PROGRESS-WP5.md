# WP5 progress: the definability layer (table lemma inside a CTM)

Design: [`core/E1154/CTM/DEFINABILITY-DESIGN.md`](core/E1154/CTM/DEFINABILITY-DESIGN.md) (WP3).
Target: `tableLemmaIn : TableLemmaIn (coding N)` for every transitive model `N`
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

| Piece | File | State |
|---|---|---|
| Finite games: value, finite certificates, simulation | `core/E1154/CTM/FinGame.lean` | done (local 4.36) |
| Codes of moves, options, assignments; row codes; lookups | `core/E1154/CTM/Coding.lean` | in progress |
| Coded game of one group; bridge to `avoidWin` | `core/E1154/CTM/CodedGame.lean` | next |
| Coded closure, thinning, hit test, `Exc` | | planned |
| Run inside `N`; `Tstar`, `Lfin`, `excCode`, `finalT` | | planned |
| Definability over `N` | `ctm/E1154/CTM/Definable/` | planned |

## Dependencies

- WP1: refactored core (essential `deps`/`digitDeps`, least-code Game choices with
  `fcode`/`gcode`, `Setup.sel`, relative `hYd`); port of core to 4.37 (`E1154Core`);
  `ctm/E1154/CTM/Reals.lean` (`realCode`, `definable_linear_le`).
- WP3: `Coding`, `TableLemmaIn` (`AssemblyStubs.lean`); Lemma C (`AssemblyRows.lean`).
