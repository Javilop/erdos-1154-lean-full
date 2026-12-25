# WP1 progress: reals and dimension in CTMs, and the port

Owner: WP1. Plan steps S10, S11, the first half of S12, and the port of `core` and of the
toolkit CTM package to Lean 4.37.0-rc1 / Mathlib `d747d52` / topology-by-example `bc1c08a`.

## Interfaces (frozen names)

| Name | File | Status |
|---|---|---|
| `ForcingToolkit.CTM.dy`, `cut`, `cutVal`, `cut_injective`, `cut_add`, `cut_neg`, `cut_mul`, `dy_lt_iff`, `binVal` | `E1154/CTM/RealsCut.lean` | proved (local 4.36 build) |
| `codeDim`, `codeDim2`, `codeDim_univ`, `codeDim2_univ`, `dimH_le_codeDim`, `lt_codeDim2_iff` | `E1154/CTM/DimensionCode.lean` | proved (local 4.36 build) |
| `realCode`, `decode`, `RealsIn`, `codeSet`, `SetIn`, `realsOf`, `IsSubringOfRealsIn`, `IsSubfieldOfRealsIn`, `planeCode`, `codeSet2`, `Set2In`, `lineGraph`, `planeGraph`, `LineCodeIn`, `PlaneCodeIn`, `codeDimIn`, `codeDim2In`, `codeDimIn_univ`, `codeDim2In_univ` | `E1154/CTM/Reals.lean` | proved, first CI build pending |
| `RenWangIn`, `renWangIn_univ_iff`, `DichotomyIn`, `dichotomyIn_univ_iff`, `DichotomyInZF`, `dichotomyInZF_iff` | `E1154/CTM/Interfaces.lean` | proved, first CI build pending |
| ring closure of `RealsIn`, `Real.ofDigits` bridge, `setIn_secX`, `codeDimIn_le_one`, `codeDimIn_union`, bounded parts, definability of the code relations | `E1154/CTM/WP1Stubs.lean` | stubs `-- TODO(WP1)` |

## Log

| Time (UTC) | Lines | Theorems | Note |
|---|---|---|---|
| 18:10 | 0 | 0 | start; read plan, TBE `Layer002`, `FilterMiller.Reals`/`Calculus`, `PartitionTight.Uniform` |
| 18:22 | — | — | fixed core CI (Lake 4.36 builds only modules under roots or globs): `57d2631` |
| 18:24 | — | — | fixed toolkit CTM axiom count (wrapped `#print axioms` output): toolkit `c84efec` |
| 19:05 | ~620 | 52 | interfaces pushed (this commit) |

## Blockers and long poles

- 4.37 builds are CI-only (no local 4.37 toolchain or Mathlib cache); the first TBE closure
  build takes about an hour and is cached afterwards.
- The core refactor requested by WP3/WP5 (selector and canonical choices as data,
  `Setup.explicit`) comes next, on 4.36, then the port.
