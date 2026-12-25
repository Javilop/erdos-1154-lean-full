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
| `Real.ofDigits` bridge (`realsIn_binVal`, `exists_binVal`), `setIn_secX`, `codeDimIn_union`, line bounded parts (takes `SetIn N S`), definability of the code relations for WP5 (`definable_isRealCode`, `definable_linear_le`, `definable_planeCode_linear_le/lt`, `definable_mem_limsupSet`) | `E1154/CTM/WP1Stubs.lean` | stubs `-- TODO(WP1)`; none used by another package on main |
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

## Blockers and long poles

- 4.37 builds are CI-only; the branch `wp1-work` (workflow `wp1.yml`) checks each step before
  it goes to `main`, so `main` stays green for the other packages. Local typechecking uses a
  signature shim of the TBE declarations (never pushed; `rdef`/`zfdef` are CI-only).
- The plane bounded-parts fact needs `Set2In N Y`: the codes of the parts are chosen inside
  `N` (agreed with WP3, `4c6d405`).
- Rate: about 2250 lines of checked Lean in `ctm/E1154/CTM/{Reals*,Dimension*,Interfaces}`
  plus the core refactor (+341/−71), in about 2 h of work since the interfaces: about 400
  lines/hour.
- Next: the remaining stubs (none on the critical path of another package): definability of
  code relations for WP5 if WP5 asks, `codeDimIn_union`, line bounded parts, `setIn_secX`, the
  `Real.ofDigits` bridge.
