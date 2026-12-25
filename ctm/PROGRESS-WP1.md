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
| ring closure of `RealsIn`, `Real.ofDigits` bridge, `setIn_secX`, `codeDimIn_le_one`, `codeDimIn_union`, bounded parts (line and plane), `set2In_prod`, `set2In_inter_sq`, `codeDimIn_le_codeDim2In_sq`, definability of the code relations (line and plane codes) | `E1154/CTM/WP1Stubs.lean` | stubs `-- TODO(WP1)` |

## Log

| Time (UTC) | Lines | Theorems | Note |
|---|---|---|---|
| 18:10 | 0 | 0 | start; read plan, TBE `Layer002`, `FilterMiller.Reals`/`Calculus`, `PartitionTight.Uniform` |
| 18:22 | — | — | fixed core CI (Lake 4.36 builds only modules under roots or globs): `57d2631` |
| 18:24 | — | — | fixed toolkit CTM axiom count (wrapped `#print axioms` output): toolkit `c84efec` |
| 18:46 | 933 | 67 | interfaces pushed (`7f19ed7`); typechecked locally on 4.36 against a signature shim of the TBE declarations used |
| 19:10 | 965 | 67 | stubs for WP5 (`1062f8a`) and WP3 (`e47fcb0`); ctm CI green on 4.37 with TBE, axiom report standard |
| 19:15 | +341/−71 in core | — | core refactor (choices as data or canonical) building locally on 4.36 |

## Blockers and long poles

- 4.37 builds are CI-only (no local 4.37 toolchain or Mathlib cache); the first TBE closure
  build takes about an hour and is cached afterwards.
- Core refactor (WP3/WP5 API): `Essential`/`essOf` with `mem_deps_iff`, `mem_digitDeps_iff`;
  canonical `Fk` (`mem_Fk`); `stop` as `Nat.find`; least-code game rules (`fcode`, `gcode`,
  `leastCode_eq_iff`, `avoidSubR_eq_least`, `avoidReqR_eq_least`); `Tstar_offer_eq_iff`,
  `Lfin_eq_iff`; Setup data `sel`/`sel_mem`/`codes`; `Assembly.final_props`;
  `Explicit.lean` (`Setup.explicit_all`, `Setup.explicit`, `tableLemma_rel`).
- Next: the port (all core modules in the `E1154Core` lib under 4.37), then the stubs.
- Rate so far: about 330 lines/hour of checked Lean (interfaces and refactor together).
