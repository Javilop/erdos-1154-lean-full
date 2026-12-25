# WP4 progress: a countable transitive model in which the dichotomy fails

Sources in `ctm/E1154/CTM/Mauldin*.lean`, built by the shared `ctm/` project (Lean 4.37.0-rc1,
Mathlib `d747d52`, topology-by-example `bc1c08a`) on WP1's interfaces (`E1154.CTM.Reals`,
`DimensionCode`, `Interfaces`). Axiom report: `ctm/ci/AxiomsWP4.lean`. Working branch
`wp4-mauldin` (workflow `.github/workflows/wp4.yml` runs the shared checks there).

## Route (replaces option A of plan step S20)

Option A, relativising Mauldin's CH construction inside a CH model, needs an internal
ω₁-recursion and, at every step, a witness real inside the model (Σ¹₁ absoluteness, which the
base does not provide). The route used here needs neither CH nor internal recursion:

1. `M₀` is the Mostowski collapse of a countable elementary substructure `S ⪯ ZFSet` containing
   a few parameter sets. The collapse fixes reals and countable sets of reals in `S`, so ambient
   existence theorems with hereditarily countable parameters have witnesses in `M₀`.
2. Force over `M₀` with the σ-closed poset of countable subfields of `mauldinHull s ∪ ℚ`
   (as sets of cut codes), ordered by reverse inclusion. σ-closed forcing adds no reals
   (topology-by-example `sigmaClosed_powersetIn_omega_eq`).
3. `R = ⋃ G` codes a subfield `F`, with `SetIn M₀[G] F`. `R ⊆ mauldinHull s ∪ ℚ` gives `codeDimIn ≤ s`; every
   code of `M₀[G]` lies in `M₀`, its dense set lies in `M₀` by elementarity, and one step of
   Mauldin's construction (vendored from ChironTheCentaur/formal-conjectures-proofs@3ebbe22)
   gives density, so `codeDimIn ≥ s`.

## Status

| Piece | File | State |
|---|---|---|
| Mauldin's ambient lemmas, vendored with attribution | `MauldinVendor.lean` | done, CI green (standard axioms) |
| Elementary collapse with parameters, generic union of a σ-closed family (`exists_ctm_generic_union`) | `MauldinCollapse.lean` | done, CI green (standard axioms); generic, namespace `ForcingToolkit.CTM.Collapse` |
| The model: `exists_ctm_subfield_codeDim` (every `0 < s < 1`), `exists_ctm_subring_codeDim`, `exists_ctm_not_dichotomyIn` | `MauldinMain.lean` | done, CI green (standard axioms) |

## Search record

Searched before writing (25 Dec 2026): topology-by-example `bc1c08a` (`Layer004` elementary
substructures and Mostowski collapse, `Layer005` transfer, `Layer007` `PureDelta0`/`PureFormula`,
`Layer008` Rasiowa–Sikorski, `Layer015` σ-closed forcing), Mathlib
(`FirstOrder.Language.exists_elementarySubstructure_card_eq`), ChironTheCentaur
`3ebbe22` (Mauldin), lean-forcing-toolkit (`DyadicCode`), and `gh search code` for
"elementarySubstructure mostowskiCollapse", "IsSigmaClosed", "subfield Hausdorff dimension CH".
No existing internal Mauldin and no lemma "the collapse of an elementary substructure fixes
hereditarily countable sets" were found.
