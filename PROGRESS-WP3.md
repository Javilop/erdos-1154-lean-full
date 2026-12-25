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
| Uniform formulas (S19) | `ctm/.../FinalSyntax`, `FinalReals`, `FinalDim` | done, no sorry, locally compiled against a stand-in, CI for the real 4.37 build | `UF.pure`, `recT_iff`, `addT/mulT/powT/pairT_iff`, `valF_iff`, `countF_iff`; `realT_iff`, `ringT_iff`; `lineT_iff`, `expT_iff`, `coverT_iff`, `witT_iff`, `dim0T_iff`, `dim1T_iff` |
| Faithful sentence, `ConsistentWithZFC` (S19) | `ctm/.../FinalSentence`, `FinalTheorem` | done, no sorry: `Satisfies N e1154Sentence ↔ DichotomyIn N` for every transitive `N`; certificate from one CTM | `dichoT_iff`, `e1154Sentence_iff`, `consistentWithZFC_of`, `consistentWithZFC_of_stages` |

## Measured

- 25 Dec 18:45-19:45: 610 lines of Lean (3 modules) + 122 lines of design (`DEFINABILITY-DESIGN.md`), about 600 Lean lines/hour; local compile on Lean 4.36.0 / Mathlib fc4f59e.
- 25 Dec 19:45-20:30: `AssemblyUnion` (about 470 lines), about 600 lines/hour.
- 25 Dec, S19: `FinalSyntax` 833 + `FinalReals` 507 + `FinalDim` 561 + `FinalSentence` 111 + `FinalTheorem` 29 = about 2040 lines. That is the low end of the 2k-4k estimate.

## Open hypotheses of the reductions (who discharges them)

- `TableLemmaIn K`: WP5 (`tableLemmaIn`), which needs WP1's canonical core refactor (Route I).
- `TailGeneric K x Y C c`: WP2 (fusion into table form, freezing, Lemma `thin`, genericity), with Lemma C for the definability of the dense set.
- `ShearClosed K`: WP1, in progress as `shearClosed_of_model` (for `pairs = Set2In N`, `planeCode = PlaneCodeIn N`).
- `View.Facts (view N)`: WP1, done on main (812a923; `lineCodeIn_zcode` proved in b53b97e). `view_facts` and `stagesIn_slalomNull` have no WP1 sorry left.
- `StagesIn.Reflect`: WP3 (Lemma `reflect` from topology-by-example's iteration), not started.

## Blockers

- None for S19. The final certificate `consistentWithZFC_of_stages` still depends on the open hypotheses above (the stubs of `AssemblyStubs`/`AssemblyStubsCTM`, `StagesIn.Reflect`, the model of the iteration).
