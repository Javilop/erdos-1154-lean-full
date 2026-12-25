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
| `IterandFront` | Lemma `one` inside a model (first step of `TailGeneric`): `exists_front_in` (for a dense open `E ∈ N`, `q ≤ₙ p` and finitely many `V w ∈ E` below `q`, one in every generic through `q`), `exists_reading` (if `p` forces `τ` into a ground set `a`, then `q ≤ₙ p` and a finite table `w ↦ b w ∈ a` with `V w ⊩ τ = b w`) | done, CI green |
| `IterandTreeIter` | the fields of topology-by-example's `TreeIteration` that the iterand satisfies: `IterLeAt` (`≤ₙ` on codes), `IterLeAt.le`, `iterLeAt_refl`, `IterLeAt.trans`, `IterLeAt.mono`, `iterLeAt_fusion` (internal fusion sequences), `iterSpec_eval`, `iterSpec_allProper`; missing: `test` (pure `Δ₀` form of `LeN`) and `narrow` | done, CI green |
| `IterandCoord` | the generic filter at a coordinate: `exists_step_coord` (keeps the last conjunct of `CSIterSucc.Stage.split`: `H` contains `val G_α (p α)` for every `p ∈ G` with `α ∈ dom p`), `iterSpec_exists_coord` (generic slalom, `IsSlalom`, `SlalomIn`, and the generic branch at `α` lies in the tree of every condition of `G` at `α`) | done, CI green |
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
| 21:50 | 3,705 | 297 | `IterandStageReflect`, `IterandReflect` (Lemma `reflect`), `IterandSlalom` (generic slalom, `IsSlalom`, `SlalomIn`); CI green on 4.37 (`3f18b94`) |
| 22:10 | 3,943 | 302 | `IterandFront`: Lemma `one` inside every model, front form and name-reading form; CI green on 4.37 first try (`0bea186`) |
| 22:25 | 4,192 | 313 | `IterandTreeIter` (the `TreeIteration` fields the iterand satisfies), `IterandCoord` (generic filter and branch at each coordinate, against the conditions of `G`); CI green on 4.37 (this commit) |

## Measured

- `IterandTree`: about 1,000 lines in about 30 minutes of writing plus local compiles,
  i.e. roughly 1,500-2,000 lines/hour for combinatorics with a clear paper proof.
- Definability (the `IterandCode` layer) will be slower: every predicate needs a
  `DefinablePred` proof through `FilterMiller` `Term`s (`rdef`).

## Blockers and long poles

- The definability layer (S3, S4 inside the model) is done: `IterandPoset`, `IterandProper`.
- S6 (localization) is not needed by the final certificate: `FinalTheorem.consistentWithZFC_of_stages`
  asks for `Trap`, `Reflect`, `IsSlalom` and `SlalomIn` only.
- **Long pole: `TailGeneric`** (core `AssemblyStubs.lean`, assigned to WP2). It is the forcing
  half of Proposition `tail`: §5.3 (fusion of the iteration into table form with `θ` activated
  first), §6 (freezing the branches below `θ`), Lemma `thin`, and genericity through a dense set
  of the ground model (definable because `GoodThin` is arithmetical in the row codes,
  `AssemblyRows.noHit_iff_rows`). Two prerequisites outside WP2: the concrete `Coding` of a
  stage `N_θ` (WP3/WP1), against which `TailGeneric` must be proved, and WP5's `tableLemmaIn`.
  Estimated at several thousand lines. Plan:
  1. Lemma `one` for one iterand: **done** (`IterandFront.exists_reading`).
  2. Lemma `iteration` and the fusion of §5.3 for `csIterPoset`. topology-by-example already
     has this machinery for its class `TreeIteration` (`TreeIteration/Fusion.lean`
     `treeIterFusion`, `ScheduleFusion.lean` `treeIter_fusion_meet`, `ScheduleHistory.lean`:
     dovetailed protection of finitely many coordinates per round, exactly the paper's
     schedule; about 2,800 lines with `FusionMix*`, `Local*`). Our iterand cannot instantiate
     `TreeIteration` as it stands, for two reasons:
     - its field `narrow` bounds the colours of an antichain by `width n`, a function of `n`
       only, while `≤ₙ` here keeps every node up to the height `ell n T`, whose number depends
       on `T`;
     - its field `test` needs `≤ₙ` as a pure `Δ₀` formula, while `LeN` is arithmetical through
       the norms.

     The fusion chain (`Basic`, `FusionChoice`, `FusionSequence`, `FusionStage`,
     `FusionInternal`, `FusionGood`, `FusionAssembly`, `Fusion`, `LocalBasic`, `LocalUniform`,
     `LocalKeep`, `ScheduleHistory`, `ScheduleChoice`, `ScheduleFusion`, `Schedule`: about
     1,700 lines) does not use `narrow`. It uses `test` only in `LocalUniform.uniform_formula`,
     which needs one `ZFFormula` defining `≤ₙ` in every generic extension. Suggested route:
     - parametrise that chain over a class without `narrow`, with "one formula defines `leAt`
       in every transitive model" in place of `pure`/`test_iff`, as `IterandStageReflect` did
       for the Miller reflection, and put it in `lean-forcing-toolkit`;
     - instantiate it with `IterandTreeIter`.

     The missing piece for the instance is a uniform formula for `LeN`. `IterandProper.def_leN`
     and WP1's `ArithBridge` give one formula per model (`DefinablePred N`), not one for all
     models. One option is a uniform version of `ArithBridge` for primitive recursive matrices.
  3. Table form and freezing: canonical evaluation of the readings at each coordinate, as in
     §5.3 "The limit", and legal histories.
  4. Lemma `thin` and the genericity argument, with WP5's `GoodThin` and `noHit_iff_rows`.
- No blockers.
