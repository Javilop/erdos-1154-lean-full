# WP3 progress (forcing assembly: S12 second half, S15-S19)

Files: `core/E1154/CTM/Assembly{Rows,Stubs,Tail}.lean` (Lean 4.36, core project, built by `check.yml`);
`ctm/E1154/CTM/AssemblyUnion.lean` (ctm project, on WP1's `codeDim`; also compiles on 4.36 locally);
`Final*.lean` (S19) goes to `ctm/` since it needs topology-by-example (Lean 4.37).

| Step | Module | Status | Main theorems |
|---|---|---|---|
| Lemma C (S15) | `AssemblyRows` | done, compiles, standard axioms | `paths_iff_rows`, `paths_iff_candidates`, `lemmaC`, `noHit_iff_rows`, `avoidWords_iff_rows`, `offer_iff_rows` |
| Interfaces | `AssemblyStubs` | frozen v1 (statements only, no sorry) | `Coding`, `TableLemmaIn`, `GoodThin`, `FrozenSystem`, `TailGeneric` |
| Prop `tail` (S16) | `AssemblyTail` | reduction done, compiles, standard axioms | `trapAt_of` (from `TableLemmaIn`, `TailGeneric`, `ShearClosed`), `avoid_of_not_mem_Zset`, `shear_box` |
| Thm `union`, main dichotomy (S17-S18) | `ctm/.../AssemblyUnion` | reduction done, compiles (4.36 local), standard axioms | `union_bound_in`, `dichotomy_in`, `main_dichotomy_in`, `zcode_hasExponent`, `slalomNull_of_codes` |
| Lemma `reflect` (S17) | | stated (`StagesIn.Reflect`); proof from the iteration (ℵ₂-c.c., closure points) open | |
| Final model as a `View` | `ctm/.../FinalView` | done (CI-checked only): `view N`, `view_facts` from WP1, `dichotomyIn_of` : `DichotomyIn N` | `dichotomyIn_of`, `renWangIn_iff_view` |
| Faithful sentence, `ConsistentWithZFC` (S19) | `ctm/.../Final*` | in progress: reuse search done, uniform Δ0 arithmetic layer being written | |

## Measured

- 25 Dec 18:45-19:45: 610 lines of Lean (3 modules) + 122 lines of design (`DEFINABILITY-DESIGN.md`), about 600 Lean lines/hour; local compile on Lean 4.36.0 / Mathlib fc4f59e.
- 25 Dec 19:45-20:30: `AssemblyUnion` (about 470 lines), about 600 lines/hour.

## Open hypotheses of the reductions (who discharges them)

- `TableLemmaIn K`: WP5 (`tableLemmaIn`), which needs WP1's canonical core refactor (Route I).
- `TailGeneric K x Y C c`: WP2 (fusion into table form, freezing, Lemma `thin`, genericity), with Lemma C for the definability of the dense set.
- `ShearClosed K`: WP1 (the integer shift keeps `Y` in the model and its internal dimension).
- `View.Facts (view N)`: WP1 (requested: `set2In_prod`, `set2In_inter_sq`, `codeDimIn_le_codeDim2In_sq`, plane bounded parts, `LineCodeIn N (zcode S K)`).
- `StagesIn.Reflect`: WP3 (Lemma `reflect` from topology-by-example's iteration), not started.

## Blockers

- S19 (faithful sentence): topology-by-example builds uniform sentences with `PureDelta0`/`PureFormula` (Layer007: membership, Boolean operations, bounded quantifiers, `isOmega`). There is no arithmetic on `ω` there. Expressing `DichotomyIn` uniformly needs Δ0 arithmetic and the cut codes as a new generic layer, estimated at 2k-4k lines. This is the long pole of WP3.
