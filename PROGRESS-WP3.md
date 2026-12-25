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
| Lemma `reflect` (S17) | `ctm/.../FinalReflect` | done, no sorry, standard axioms (CI 51848713299): reduction to reflection of functions to a stage | `UF.definable`, `limT_iff`, `limS_iff`, `inLimS_planeCode`, `definable_relS`, `reflect_of_stages`, `trap_of_trapAt` |
| Glue for the iteration | `ctm/.../FinalIteration` | done, no sorry, standard axioms: stages of `iterSpec`, Reflect from WP2's `iterSpec_reflect_stage`, slaloms from `iterSpec_exists_slalom`, Trap from `trapAt_of` + WP1's `shearClosed_of_model`/`realsIn_sub_floor`, CTM of CH from `exists_ctm_ch_constructible`, generic from `exists_generic` | `iterStages_reflect`, `iterStages_isSlalom`, `iterStages_slalomIn`, `iterStages_trap`, `dichotomyIn_iteration`, `consistentWithZFC_of_inputs`, `consistentWithZFC_of_renWang`, `consistentWithZFC_of_parts` |
| For WP5 (TableLemmaIn, agreed split) | `core/.../ExcDataPrim`, `ctm/.../Definable/CodingIn` | done, no sorry; ExcDataPrim compiled locally (4.36), standard axioms | `exists_excData` (primitive recursive `ExcData` for rational `C, t, d`; `lsearch`, `ceilDiv`, `floorRoot`, `thrN`), `codingIn N : Coding` |
| For WP5: final tables on codes | `core/.../CodedFinalT` | done, no sorry, compiled locally (4.36), standard axioms | `subRC_iff`, `reqRC_iff` (Avoid's least choices on codes), `finalValC_iff`, `finalRowC_iff` (row code of `finalT Ts ℓ₁ y` from the oracles of `Ts`, uniformly in `ℓ₁`), `arith_finalRowC` |
| For WP2: Lemma `thin` at one coordinate | `ctm/.../IterandThin` | done, no sorry, compiled locally (4.36), standard axioms; no rate hypothesis needed (`IsCond T` is the full rate for the capped norm) | `capP_of_loss`, `thin_isCond` (loss `2^{ε_k}`, `ε = o(B_k)`), `prune_isTree`, `succF_prune`, `thin_prune` |
| Certificate with WP5's table lemma | `ctm/.../FinalCertificate` | done, CI 51860989434 green, standard axioms | `consistentWithZFC_of_renWang_tail`: `ConsistentWithZFC DimDichotomy` from Ren–Wang and `TailGeneric` only (TableLemmaIn discharged by WP5's `tableLemmaIn_ctm`) |
| TailGeneric: Lemma `thin` for tables | `ctm/.../TailThin` | done, no sorry, compiled locally (4.36), standard axioms | `coordTree enc T i y` (tree at coordinate `i` read from ground tables along a history), `coordTree_isTree`, `succF_coordTree`, `wdOf_image`, `coordTree_thin` (thinning with `LossBound`, `LittleO` keeps `IsCond`) |
| TailGeneric: limit | `ctm/.../TailLimit` | done, CI 51865483083 green, standard axioms: `treeIter_fusion_rounds`, fusion whose round requirement `R n u h q h'` sees the schedule histories (no monotonicity), returns the internal sequence, `StepR` facts and a lower bound | `StepR`, `stepR_def`, `treeIter_fusion_rounds` |
| TailGeneric: table form | `ctm/.../TailTable` (next) | design agreed with WP2 (see below) | waiting for WP2's `TailRound` definability and `exists_round` |
| Final model as a `View` | `ctm/.../FinalView` | done (CI-checked only): `view N`, `view_facts` from WP1, `dichotomyIn_of` : `DichotomyIn N` | `dichotomyIn_of`, `renWangIn_iff_view` |
| Uniform formulas (S19) | `ctm/.../FinalSyntax`, `FinalReals`, `FinalDim` | done, no sorry, locally compiled against a stand-in, CI for the real 4.37 build | `UF.pure`, `recT_iff`, `addT/mulT/powT/pairT_iff`, `valF_iff`, `countF_iff`; `realT_iff`, `ringT_iff`; `lineT_iff`, `expT_iff`, `coverT_iff`, `witT_iff`, `dim0T_iff`, `dim1T_iff` |
| Faithful sentence, `ConsistentWithZFC` (S19) | `ctm/.../FinalSentence`, `FinalTheorem` | done, no sorry: `Satisfies N e1154Sentence ↔ DichotomyIn N` for every transitive `N`; certificate from one CTM | `dichoT_iff`, `e1154Sentence_iff`, `consistentWithZFC_of`, `consistentWithZFC_of_stages` |

## Measured

- 25 Dec 18:45-19:45: 610 lines of Lean (3 modules) + 122 lines of design (`DEFINABILITY-DESIGN.md`), about 600 Lean lines/hour; local compile on Lean 4.36.0 / Mathlib fc4f59e.
- 25 Dec 19:45-20:30: `AssemblyUnion` (about 470 lines), about 600 lines/hour.
- 25 Dec, S19: `FinalSyntax` 833 + `FinalReals` 507 + `FinalDim` 561 + `FinalSentence` 111 + `FinalTheorem` 29 = about 2040 lines. That is the low end of the 2k-4k estimate.
- 25-26 Dec, glue: `FinalReflect` 342 + `FinalIteration` 122 = about 460 lines, roughly 1.5 h (about 300 lines/hour, including CI round trips).
- 26 Dec, for WP5: `ExcDataPrim` 313 + `CodingIn` 66 lines, plus `consistentWithZFC_of_parts`; about 1 h.
- 26 Dec, for WP5: `CodedFinalT` 710 lines (least codes, semantics, arithmeticity); about 1.5 h, about 470 lines/h.
- 26 Dec, for WP2: `IterandThin` 164 lines; about 25 min. Next for TailGeneric: ask WP2 (its run ends 01:10; §5.3 `treeIter_fusion_meet` fixes TF/sys/Forces).
- 26 Dec, TailGeneric: `TailThin` 224 lines; about 40 min.

## Open hypotheses of the reductions (who discharges them)

- `TableLemmaIn K`: WP5 (`tableLemmaIn`), which needs WP1's canonical core refactor (Route I).
- `TailGeneric K x Y C c`: WP2 (fusion into table form, freezing, Lemma `thin`, genericity), with Lemma C for the definability of the dense set.
- `ShearClosed K`: WP1, done on main (5a2ce43, `shearClosed_of_model`); `realsIn_sub_floor` (d8f99a3) discharges `trapAt_of`'s `hX`. Both are used in `iterStages_trap`.
- `View.Facts (view N)`: WP1, done on main (812a923; `lineCodeIn_zcode` proved in b53b97e). `view_facts` and `stagesIn_slalomNull` have no WP1 sorry left.
- `StagesIn.Reflect`: done (`iterStages_reflect`, from WP2's `iterSpec_reflect_stage`).
- What `consistentWithZFC_of_inputs` still assumes, for every final model `M[G]` of `iterSpec` over a CTM of CH: `RenWangIn M[G]` and `TailInputs` at every stage (a coding `K` of the stage with `TableLemmaIn K` (WP5) and `TailGeneric` (WP2)).

## Decision (coordinator, 25 Dec): toolkit extraction after the assembly

`FinalSyntax` and the other generic pieces (`UF.definable`, the limsup formulas of `FinalReflect`, `StageReflect`, ...) move to `Javilop/lean-forcing-toolkit` (`ForcingToolkit/CTM/`) only AFTER the assembly is complete, in one consolidated step, so the build graph does not change mid-flight. Until then they stay in `ctm/` under the `ForcingToolkit.CTM` namespace.

## Blockers

- None on WP3's side. The certificate `consistentWithZFC_of_parts` has exactly three hypotheses:
  - `∀ N : CTM, RenWangIn N.carrier` (a named ZFC theorem);
  - `∀ N : CTM, TableLemmaIn (codingIn N.carrier)` (WP5);
  - `TailGeneric (codingIn N_θ) …` at the stages of the iteration (WP2).

## TailTable design (agreed with WP2, 26 Dec)

- Over M: P = `csIterPoset M (iterSpec M) hβ`. TF is proved dense in P over M with `TF` Definable1 over M, then moved to the quotient over `N_θ` with WP1's `quotient_dense_of_dense`.
- Rounds: `treeIter_fusion_rounds` with `R n u h q h' :=` WP2's `exists_round` properties, with Fold = `Marked h n u` and Fnew = `Marked h' (n+1) u`: `BitsRead M hβ τ (n+1) Fnew q`, `TreeRead M hβ ξ (n+1) (Fnew ∩ ξ) q` for ξ ∈ Fnew, `Activated M hβ ξ L q` (L ≥ n²) for new ξ.
- Transfer to the limit: `BitsRead` is semantic over generics, so it passes from `s n` to the limit q since G ∋ q ⇒ G ∋ s n. `TreeRead` passes through keep from round h on.
- Canonical evaluation (step 4): the tables of q are the `TreeRead` tables; `sys q` is WP1's `TailFreeze` freeze at G_θ.
- `Forces q' q T' := Q.Le q' (pruneCond q T')`, where `pruneCond` prunes each tail tree along `T'.offer` (canonical names). Then:
  - thin: `TailThin.coordTree_thin` coordinatewise;
  - generic_path: filters are upward closed;
  - definable: `pruneCond` is definable from (q, row code of T'), and `GoodThin` is arithmetical (WP5).
