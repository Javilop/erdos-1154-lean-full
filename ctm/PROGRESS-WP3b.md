# WP3b progress: TailTable (TF, sys, pruneCond/Forces, thin, generic_path, definable)

Goal: `TailGeneric` (with WP2), then a final certificate resting on Ren–Wang alone.

## Done

- **Rational interfaces** (branch `wp3b`):
  - core `E1154/CTM/AssemblyQ.lean`: `GoodThinQ` (bucket ratio `q : ℚ`), `TableLemmaInQ`,
    `TailGenericQ` (box constant `C : ℚ`), `trapAt_ofQ`. Reason: the dense set must be definable
    over `N_θ`, and `GoodThin` has two ambient reals (`C`, `q`); both are rational where used.
  - ctm `Definable/TableLemmaInQ.lean`: WP5's proof with `q = 1 + (d - 2t)/(16t) : ℚ`.
  - ctm `TailDensityQ.lean`: `TailFormQ`, `TailFormQ.tailGenericQ` (WP1's density argument).
  - ctm `FinalCertificateQ.lean`: `consistentWithZFC_of_renWang_tailQ`: Ren–Wang and
    `TailGenericQ` at the stages give the certificate.
  - So the last obligation is: a `TailFormQ (stageModel hG θ).carrier (codingIn _) x Y C c`.

## Design of the `TailFormQ` instance

- `Q`, `H`: `stage_quotient_generic` (WP1): `Q.P = {r ∈ P : restrict r θ ∈ G}`, `H = G`.
- Ground data in `M` (a selector `Φ ∈ M`, `q ↦ Φ q`): an injection of `dom q` into `ω`, the
  `TreeRead` tables (one per coordinate and height), the `BitsRead` tables, activation `L`.
  `TF q :=` valid data exist (WP2's `TreeRead`, `BitsRead`, `Activated`; Definable1 over `M`).
- Canonical ground tables (core `TailCanon.lean`, planned): offer at `(ξ,k)` from the first table
  entry satisfied by the path (requirements only at coordinates `< ξ`), with robust defaults:
  below `L ξ` a singleton, from `L ξ` on the read family if its width is `≥ 2^{B_k/2}`, else all
  options. So `Based`, `Activation.det` and `Rate` hold on all paths; exactness holds along
  generic histories (`Activated`: stem below `L`, norms `≥ 4` above).
- Reading: digits from the `BitsRead` tables; exclusion (6) by modifying blocks `≥ k₀` where the
  prefix word is selected (never on the generic path, by `avoid_of_not_mem_Zset`).
- `sys q`: WP1's `TailFreeze` at the generic path below `θ`; index `{n // n ∈ S_q}` with the
  ordinal order.
- `pruneCond q ν` (`ν` a nice `P_θ`-name of a row code): at each tail coordinate `i` the name
  (WP2's `exists_sepName`) of `val(q i) ∩ coordTree(dec ν, i, history)` if that is a condition,
  else `val(q i)`. For `G` the guard holds by induction on `i` (`TailThin.coordTree_thin`).
- `Forces q' q T' := ∃ ν ∈ NN, val G_θ ν = rowCode T' ∧ Q.Le q' (pruneCond q ν)`.
- `definable`: parameters `Φ`, `NN`, the name of `G_θ`; `GoodThinQ` arithmetical in row codes
  (core `CodedGood.lean`, planned).

## Next

1. CI for the rational interfaces; merge.
2. core `TailCanon.lean` (canonical tables, Based/det/Rate, exactness).
3. `TailTable.lean`: TF, data selector, `sys`, coding in `N_θ`.
4. `pruneCond`, `thin`, `generic_path`; then `definable` and `CodedGood`.

## Open interfaces (with WP2)

- `exists_round` statement and definability of `BitsRead`/`TreeRead`/`Activated` (WP2,
  `wip/wp2-def`, `wip/wp2-act`).

## Pace

- 26 Dec, first session: about 330 lines (rational interfaces) in about 1.5 hours including
  the design and local core builds.
