# WP2 progress: the iterand (plan steps S3-S8)

Owner: WP2. The norm forcing of the paper (§5, "One tree") as a `ForcingPoset` definable in every
countable transitive model, Axiom A and properness, the `CSIterSpec` instance, the
`ℵ₂`-chain condition and `𝔠 = ℵ₂` in the extension (S3-S5, S7, S8), and the localization of
§5 (S6). Files: `ctm/E1154/CTM/Iterand*.lean` (Lean 4.37.0-rc1, topology-by-example `bc1c08a`).

## Route

- The paper's one-step relation `≤ₙ` is not transitive. It is replaced by a capped norm
  `nor_k(A) = max {j ≤ c_k : wd_k(A)^j ≥ 2^((j-1) B_k)}`, `c_k ≈ √B_k`. "Norms tend to infinity
  uniformly" is equivalent to the paper's rate condition, halving a family lowers the norm by at
  most one, and the orders `U ≤ₙ T` (agree up to the height `ell n T` from which the norms of `T`
  are `≥ n`, norms of `U` `≥ n` from there on) witness Baumgartner's Axiom A. Approved by the
  coordinator on 25 Dec.
- Properness from `isProperIn_of_isAxiomA`; the isomorphism condition from
  `isPicIn_of_countable` (conditions are subsets of `ω`); then `Described.supplies_spec` gives
  `AllPic`, and `AllPic.aleph2CC`, `AllPic.alephNatIn_eq`, `AllPic.continuumEqAleph2In` give S7
  and S8 (with "adds a real" from the generic branch). `CSIterStageIsoFixed` is not needed
  (risk S5: low).

## Modules

| Module | Content | Status |
|---|---|---|
| `IterandProbe` | the topology-by-example interfaces used, as `example`s | built in CI on 4.37 (run 51829352845) |
| `IterandTree` | `CappedNorm`, trees, conditions, `LeN` (refl, trans, mono, `ell_eq`), `fusion`, cones, levels, marking witnesses, `unmarked_isCond`, `exists_front`, `exists_finite_compat` (antichain clause), `isCond_full`, `exists_branching` | proved, Mathlib only, local 4.36 build; first CI build with this commit |
| `IterandNorm` | the paper's instance `paperNorm` of `CappedNorm`: capped logarithm `capNor`, halving `capNor_split` (from `wd(A ∪ B) ≤ wd A + wd B` and `c_k² ≤ B_k`), all fields | proved, local 4.36 build |
| `IterandPoset` | numbering of nodes (`Denumerable (List ℕ)`), terms for nodes and for `ex`, `B_k`, `N_k`; the conditions by one bounded formula (`iCondOn`, `iOrderOn`); `iterPoset`, `iterDescribed : BoundedQSet.Described M` | done, CI green |
| `IterandProper` | Axiom A inside every model (`iterPoset_isAxiomA`: `leSeq ∈ N` by `exists_selector_of_definable`, fusion, antichain clause via `exists_finite_compat`), `iterPoset_isProper`, `iterPoset_isPic`; definability of `NormGe`, `ell`, `LeN`, `IsCond`, cones, `Marked`, `unmarked` over any transitive model | done, CI green |
| `IterandSpec` | `iterSpec M` (the `ω₂`-iteration via `Described.spec`), `iterSpec_allPic`, `iterPoset_addsReal` (the generic branch), `iterSpec_aleph2CC`, `iterSpec_alephNatIn_eq`, `iterSpec_continuumEqAleph2In` (all under `CHIn M.carrier`) | done, CI green |
| `IterandStageReflect` | generic, namespace `ForcingToolkit.CTM.StageReflect`: topology-by-example's Miller reflection (`Miller/Reflect{Stage,Early,Continuity,Tests,Trace}`) parametrised by any `spec` with `AllPic` over `CH` (stages of `generic_upTo`; `Trace` for any countable ground set): `reflect` (definable increasing tests reflect to one stage of uncountable cofinality), `trace_eventually`, `trace_sound`, `trace_early_def`, `appears`, `earlier`, `uniform` | done, CI green; to be mirrored into `lean-forcing-toolkit` once its CTM package depends on topology-by-example |
| `IterandReflect` | Lemma `reflect` (WP3's `StagesIn.Reflect`): `reflect_stage` in the statement agreed with WP3 (any spec with `AllPic`, `CHIn M.carrier`; `f` from reals to pairs of reals, `B ⊆ ω`; `B` and `restrict f (P(ω) ∩ N_α)` in the stage `N_α`), `iterSpec_reflect_stage`; the graph is coded by reals (`code`, `Tagged`, `codedGraph`, `decoded`) | done, CI green |
| `IterandSlalom` | the generic slalom: `genNodes_level` (one node of each length), `genSlalom`, `genSlalom_isSlalom` (core `IsSlalom`), `genSlalom_slalomIn` (WP1's `SlalomIn`), `iterSpec_exists_slalom` (at every coordinate `α < ω₂`, a generic slalom over `N_α` in the final model) | done, CI green |
| `TailGeneric` (core `AssemblyStubs`), localization (S6) | the forcing input of Proposition `tail`; see "Long poles" below | hand-off |

## Log

| Time (CET) | Lines | Theorems | Note |
|---|---|---|---|
| 19:09 | 0 | 0 | start: plan, paper §§2-5, topology-by-example closure (294 modules, 234k lines) read |
| 19:29 | 220 | 0 | shared `ctm/` project and `ctm.yml` (`525ded1`); TBE closure builds in CI in about 7 min |
| 20:00 | 1,060 | 88 | `IterandTree`: the whole combinatorial core of Axiom A (`67f0f7c`, CI green on 4.37) |
| 20:25 | 1,330 | 110 | `IterandNorm`: the paper's norm as a `CappedNorm` (`1c10a2a`) |
| 20:45 | 1,950 | 160 | `IterandPoset`: the iterand as a `BoundedQSet.Described` poset in every model; CI green on 4.37 (`285e76a`) |
| 21:11 | 2,550 | 190 | `IterandProper`: Axiom A inside every model, properness, `IsPicIn`; CI green on 4.37 first try (`e0b8fe8`) |
| 21:18 | 2,718 | 200 | `IterandSpec`: the iteration `iterSpec`, `AllPic`, every iterand adds a real (`genBranch`), `ℵ₂`-c.c., alephs preserved, `𝔠 = ℵ₂` under `CH`; CI green on 4.37 first try (`194fb62`) |
| 21:50 | 3,705 | 297 | `IterandStageReflect`, `IterandReflect` (Lemma `reflect`), `IterandSlalom` (generic slalom, `IsSlalom`, `SlalomIn`); CI green on 4.37 (this commit) |

## Measured

- `IterandTree`: about 1,000 lines in about 30 minutes of writing plus local compiles,
  i.e. roughly 1,500-2,000 lines/hour for combinatorics with a clear paper proof.
- Definability (the `IterandCode` layer) will be slower: every predicate needs a
  `DefinablePred` proof through `FilterMiller` `Term`s (`rdef`).

## Blockers and long poles

- The definability layer (S3, S4 inside the model) is done: `IterandPoset`, `IterandProper`.
- **Long pole: `TailGeneric`** (core `AssemblyStubs.lean`, assigned to WP2). It is the forcing
  half of Proposition `tail`: §5.3 (fusion of the iteration into table form with `θ` activated
  first), §6 (freezing the branches below `θ`), Lemma `thin` with the maximum principle, and a
  genericity argument with a dense set of the ground model (definable because `GoodThin` is
  arithmetical in the row codes, `AssemblyRows.noHit_iff_rows`). It needs continuous reading of
  names for the countable support iteration (every real of the final model read by finite tables
  from countably many coordinates). topology-by-example's countable support framework has no
  such reading (scout verdict: NO), so this is new work, estimated at several thousand lines.
  Suggested order: (1) reading of names for one iterand from `IterandTree` fusion (`LeN`,
  `fusion`, fronts); (2) the same for `csIterPoset`, by induction on the support with
  `CSIterSucc.Stage.split`; (3) freezing and table form; (4) the dense set and genericity, with
  WP5's `GoodThin`.
- No blockers.
