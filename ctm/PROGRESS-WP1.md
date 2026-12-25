# WP1 progress: reals and dimension in CTMs, and the port

Owner: WP1. Plan steps S10, S11, the first half of S12, and the port of `core` and of the
toolkit CTM package to Lean 4.37.0-rc1 / Mathlib `d747d52` / topology-by-example `bc1c08a`.

## Interfaces (frozen names)

| Name | File | Status |
|---|---|---|
| `ForcingToolkit.CTM.dy`, `cut`, `cutVal`, `cut_injective`, `cut_add`, `cut_neg`, `cut_mul`, `dy_lt_iff`, `binVal` | `E1154/CTM/RealsCut.lean` | proved (local 4.36 build) |
| `codeDim`, `codeDim2`, `codeDim_univ`, `codeDim2_univ`, `dimH_le_codeDim`, `lt_codeDim2_iff` | `E1154/CTM/DimensionCode.lean` | proved (local 4.36 build) |
| `realCode`, `decode`, `RealsIn`, `codeSet`, `SetIn`, `realsOf`, `IsSubringOfRealsIn`, `IsSubfieldOfRealsIn`, `planeCode`, `codeSet2`, `Set2In`, `lineGraph`, `planeGraph`, `LineCodeIn`, `PlaneCodeIn`, `slalomGraph`, `SlalomIn`, `codeDimIn`, `codeDim2In`, `codeDimIn_univ`, `codeDim2In_univ` | `E1154/CTM/Reals.lean` | proved, green on 4.37 (ctm CI) |
| `RenWangIn`, `renWangIn_univ_iff`, `DichotomyIn`, `dichotomyIn_univ_iff`, `DichotomyInZF`, `dichotomyInZF_iff` | `E1154/CTM/Interfaces.lean` | proved, green on 4.37 (ctm CI) |
| `realsIn_ratCast`, `realsIn_add`, `realsIn_neg`, `realsIn_mul`, `realsIn_inv`, `realsInSubfield` (the reals of `N` form a subfield of `ℝ`), `lineCodeIn_fullCode`, `codeDimIn_le_one`, `planeCodeIn_fullCode2`, `codeDim2In_le_two`, `lineCodeIn_projCode`, `codeDimIn_le_codeDim2In_sq` | `E1154/CTM/RealsArith.lean` | proved, green on 4.37 |
| `set2In_prod`, `set2In_inter_sq` | `E1154/CTM/RealsSets.lean` | proved, green on 4.37 |
| `glue`, `exists_glue_exp`, `subset_limsupSet_glue`, `exists_glued_codes` (internal selector), `codeDim2In_le_of_bounded_parts_of_definable` | `E1154/CTM/DimensionCode.lean`, `E1154/CTM/DimensionIn.lean` | proved, green on 4.37 |
| `goodCode_iff`, `definable_goodCode`, `codeDim2In_le_of_bounded_parts` (takes `Set2In N Y`) | `E1154/CTM/DimensionDef.lean` | proved, green on 4.37 |
| `codeDim_union`, `codeDimIn_union` | `E1154/CTM/DimensionCode.lean`, `E1154/CTM/DimensionIn.lean` | proved, green on 4.37 |
| `arith_definable_gen`, `arith_definable`, `arith_real` (core `Arith` relations are definable over every transitive model; for WP5) | `E1154/CTM/Definable/ArithBridge.lean` | proved, green on 4.37 |
| `zcodeIn`, so `lineCodeIn_zcode` (WP3's `AssemblyStubsCTM`) is no longer a stub | `E1154/CTM/ZcodeIn.lean` | proved, green on 4.37 |
| `set2In_shear`, `planeDimGt_shear`, `shearClosed_of_model` (WP3's `ShearClosed` for the coding of a model), `realsIn_sub_floor` (input `hX` of `trapAt_of`) | `E1154/CTM/ShearIn.lean` | proved, green on 4.37 |
| `frozenSystem_freeze`, `legal_merge`, `legal_restrictTail_of_eq`, `rate_freeze`, `avoidWords_freeze`, `val_freezeReading_restrictTail` (freezing below `θ`, for WP2's `TailGeneric`) | `core/E1154/CTM/TailFreeze.lean` | proved, green on 4.36 and 4.37 (`58537fd`) |
| `TailForm`, `TailForm.tailGeneric` (the density argument of `TailGeneric` in `N_θ`) | `E1154/CTM/TailDensity.lean` | proved, green on 4.37 (`58537fd`) |
| `Projection`, `isGeneric_genOn`, `quotient`, `quotient_le_iff`, `quotient_isGeneric` (factor lemma), `quotient_dense_of_dense`; `csIterProjection`, `csIter_quotient_generic`; `stage_quotient_generic` | `E1154/CTM/QuotientGeneric.lean`, `QuotientCS.lean`, `QuotientStage.lean` | proved, green on 4.37 (`bd797d8`; stage version on `wp1-work`) |
| `Real.ofDigits` bridge (`realsIn_binVal`, `exists_binVal`), `setIn_secX`, line bounded parts (takes `SetIn N S`) | `E1154/CTM/WP1Stubs.lean` | stubs `-- TODO(WP1)`; not used by `FinalView`, `AssemblyUnion` or WP3's `Final*` (checked) |
| the core sources under Lean 4.37 (`E1154Core`, a default target of `ctm`) | `ctm/lakefile.toml`, `ctm/ci/AxiomsCore.lean` | green on 4.37; `tableLemma`, `erdos1154_conditional`, `tableLemma_rel`, `Setup.explicit` standard axioms |

## Log

| Time (UTC) | Lines | Theorems | Note |
|---|---|---|---|
| 18:10 | 0 | 0 | start; read plan, TBE `Layer002`, `FilterMiller.Reals`/`Calculus`, `PartitionTight.Uniform` |
| 18:22 | — | — | fixed core CI (Lake 4.36 builds only modules under roots or globs): `57d2631` |
| 18:24 | — | — | fixed toolkit CTM axiom count (wrapped `#print axioms` output): toolkit `c84efec` |
| 18:46 | 933 | 67 | interfaces pushed (`7f19ed7`); typechecked locally on 4.36 against a signature shim of the TBE declarations used |
| 19:10 | 965 | 67 | stubs for WP5 (`1062f8a`) and WP3 (`e47fcb0`); ctm CI green on 4.37 with TBE, axiom report standard |
| 19:15 | +341/−71 in core | — | core refactor (choices as data or canonical) building locally on 4.36 |
| 19:25 | — | — | refactor on main (`fd3acc1`); port: all core modules build in `E1154Core` under 4.37 (`d2ac230`) |
| 19:40 | 1500 | 120 | subfield of `ℝ` (`RealsArith`): first `rdef` attempt on product-valued terms timed out; restated over `Nat.pair` numbers (`flat`), builds in 8 s (`34f2a73`) |
| 20:00 | 1800 | 150 | plane full codes, projections, squares, boxes; `E1154Core` a default target with `AxiomsCore` (`1f18fb3`); bounded-parts stubs take the set of `N` (`4c6d405`, with WP3) |
| 20:10 | 1950 | 175 | countable stability via the internal selector and gluing (`19e5c10`) |
| 20:16 | 2251 | 199 | definability of good codes (`DimensionDef`), last input of WP3's `FinalView` from WP1 |
| 20:35 | 2400 | 210 | `ArithBridge` for WP5 (`4b890f4`); Lake resolves a module to the last matching lib, so WP5's core modules get their own lib declared last (`ef31034`); `codeDimIn_union` |
| 20:45 | 2510 | 216 | `zcodeIn`: the last WP1 placeholder proof on the path of `FinalView.dichotomyIn_of` (`b53b97e`) |
| 21:00 | 2910 | 236 | `ShearIn`: shears keep `Set2In N` (for `z = ±1` by separation in `P(ω)^N × P(ω)^N`, then composition) and `dim > s` (sheared codes, arithmetical in the code) |
| 21:20 | 3270 | 251 | `TailFreeze` (core) and `TailDensity`: WP1's parts (A) and (B) of `TailGeneric`, agreed with WP2 (`58537fd`) |
| 21:40 | 3670 | 259 | factor lemma: the quotient by a projection is generic over the intermediate model; countable support instance; density transfer (`bd797d8`) |
| 21:50 | 3728 | 260 | `stage_quotient_generic`: the quotient over WP3's stage model |

## Blockers and long poles

- 4.37 builds are CI-only; the branch `wp1-work` (workflow `wp1.yml`) checks each step before
  it goes to `main`, so `main` stays green for the other packages. Local typechecking uses a
  signature shim of the TBE declarations (never pushed; `rdef`/`zfdef` are CI-only).
- The plane bounded-parts fact needs `Set2In N Y`: the codes of the parts are chosen inside
  `N` (agreed with WP3, `4c6d405`).
- Rate: 3728 lines of checked Lean in the WP1 files (`ctm/E1154/CTM/{Reals*,Dimension*,Interfaces,
  WP1Stubs,ZcodeIn,ShearIn,TailDensity,Quotient*,Definable/ArithBridge}`, core `TailFreeze`), plus
  the core refactor (+341/−71), in about 3 h 40 min of work: about 1000 lines/hour.
- The remaining stubs are off the critical path (checked against the axiom dependencies of
  `FinalView` and WP3's `Final*`): line bounded parts, `setIn_secX`, the `Real.ofDigits` bridge.
- `TailGeneric` (long pole): WP1 supplies freezing, the density argument (`TailForm`) and the
  quotient (`Q`, `H`, `generic`, and `tf_dense` from a ground-definable dense `TF`). Still open:
  `TF`, `sys`, `Forces`, `thin`, `generic_path` (WP2's fusion, Lemma `thin`) and `definable`
  (WP5's row codes for `K.index`/`K.tables`/`K.reading` of the stage model).
