# WP3 progress (forcing assembly: S12 second half, S15-S19)

Files: `core/E1154/CTM/Assembly*.lean` (Lean 4.36, core project, built by `check.yml`);
`Final*.lean` (S19) will go to `ctm/` since it needs topology-by-example (Lean 4.37).

| Step | Module | Status | Main theorems |
|---|---|---|---|
| Lemma C (S15) | `AssemblyRows` | done, compiles, standard axioms | `paths_iff_rows`, `paths_iff_candidates`, `lemmaC`, `noHit_iff_rows`, `avoidWords_iff_rows`, `offer_iff_rows` |
| Interfaces | `AssemblyStubs` | frozen v1 (statements only, no sorry) | `Coding`, `TableLemmaIn`, `GoodThin`, `FrozenSystem`, `TailGeneric` |
| Prop `tail` (S16) | `AssemblyTail` | reduction done, compiles, standard axioms | `trapAt_of` (from `TableLemmaIn`, `TailGeneric`, `ShearClosed`), `avoid_of_not_mem_Zset`, `shear_box` |
| Thm `union`, Lemma `reflect`, main dichotomy (S17-S18) | `AssemblyUnion` | next | |
| Faithful sentence, `ConsistentWithZFC` (S19) | `ctm/.../Final*` | after S18 | |

## Measured

- 25 Dec 18:45-19:45: 610 lines of Lean (3 modules) + 122 lines of design (`DEFINABILITY-DESIGN.md`), about 600 Lean lines/hour; local compile on Lean 4.36.0 / Mathlib fc4f59e.

## Open hypotheses of the reductions (who discharges them)

- `TableLemmaIn K`: WP5 (`tableLemmaIn`), which needs WP1's canonical core refactor (Route I).
- `TailGeneric K x Y C c`: WP2 (fusion into table form, freezing, Lemma `thin`, genericity), with Lemma C for the definability of the dense set.
- `ShearClosed K`: WP1 (the integer shift keeps `Y` in the model and its internal dimension).

## Blockers

- None for S16-S18 statements. The final theorem depends on the three hypotheses above.
