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
| `IterandTreeIter` | the fields of topology-by-example's `TreeIteration` that the iterand satisfies: `IterLeAt` (`≤ₙ` on codes), `IterLeAt.le`, `iterLeAt_refl`, `IterLeAt.trans`, `IterLeAt.mono`, `iterLeAt_fusion` (internal fusion sequences), `iterSpec_eval`, `iterSpec_allProper`; `iterLeAt_narrowFin` (an `n`-refinement compatible with finitely many members of an antichain: the finite form of `narrow`) | done, CI green |
| `IterandCoord` | the generic filter at a coordinate: `exists_step_coord` (keeps the last conjunct of `CSIterSucc.Stage.split`: `H` contains `val G_α (p α)` for every `p ∈ G` with `α ∈ dom p`), `iterSpec_exists_coord` (generic slalom, `IsSlalom`, `SlalomIn`, and the generic branch at `α` lies in the tree of every condition of `G` at `α`) | done, CI green |
| `FinTree/*` (22 files) | topology-by-example's tree-iteration files (`TreeIteration/{Basic, FusionStage, FusionInternal, FusionGood, FusionAssembly, Fusion, FusionMixFunction, FusionMixCondition, FusionMixOrder, FusionMix, LocalBasic, LocalUniform, LocalKeep, LocalFormula, LocalProjection, LocalFibre, LocalSuccessor, LocalBranches, ScheduleHistory, ScheduleFusion, Schedule}`, Apache-2.0, notices kept) ported to the class `FinTreeIteration` (namespace `TopologyByExample.Forcing.FinTree`). The class has `narrowFin` (finite narrowing) in place of `width`/`narrow`, and its bounded test may use four auxiliary parameters from every transitive model. Adapted: `Basic`, `LocalUniform`, `LocalKeep`, `LocalFormula` (auxiliary parameters), `LocalSuccessor` (`narrowFin_successor`); new `LocalNarrowFin` (`narrowFin_fibre`, in place of `LocalNarrow`) and `LocalFinite` (from `Sacks/Localize.lean` without the colour bound: `narrowFin_successor_fin`, and `treeIter_keep_predense_finite`, Lemma `iteration` as finite localization) and `Slalom` (`treeIter_slalom`: every `f : ω → A` of the extension lies in a ground slalom with finite slices, from `sacksIter_slalom` without the bound). Results: `treeIterFusion`, `treeIter_fusion_meet`, `treeIter_schedule(_generic)`, `treeIter_mix`, `TreeIterLocal.{uniform_formula, keep_formula, pullback, narrowFin_successor, mix_branches}`, `definable_treeIterKeep` | done, CI green (51856006872; `LocalFinite` 51858114216; `Slalom` 51859699306); generic, a candidate for `lean-forcing-toolkit` (extraction after the assembly, coordinator decision) |
| `IterandFinTree` | the iterand as a `FinTreeIteration` (`iterFinTree`). The bounded test `iTest` for `LeN` uses the graphs of `LongGe`, `IsFst`, `NorGe`, `IsKid` (`iPar`): `NormGeOn`, `AgreeOn`, `LeAtOn`, `iTest_pure`, `normGeOn_st`, `agreeOn_st`, `leAtOn_st`, `iTest_st`, `iTest_iff`; `narrowFin` from `iterLeAt_narrowFin` | done, CI green (51854304638) |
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
| 23:05 | 5,970 | 360 | `iterLeAt_narrowFin`; `FinTree/*` (the fusion chain for `FinTreeIteration`, CI green); `IterandFinTree` (the iterand as an instance) |
| 23:25 | 7,143 | 428 | `FinTree`: narrowing and mixing files (`LocalFormula`, `LocalProjection`, `LocalFibre`, `LocalNarrowFin`, `LocalSuccessor`, `FusionMix*`, `LocalBranches`); CI green (51856006872) |
| 23:40 | 7,447 | 436 | `FinTree/LocalFinite`: `narrowFin_successor_fin`, `treeIter_keep_predense_finite` (Lemma `iteration`); CI green (51858114216) |
| 23:58 | 7,835 | 448 | `FinTree/Slalom`: `treeIter_slalom` (finite slaloms, S6 without a bound); CI green (51859699306) |
| 00:50 | 8,950 | 480 | `TailRound` (statements of the round: `ThroughC`, `OnBranch`, `IsTable`, `ReadsBy`, `BitsRead`, `TreeRead`, `Activated`), `TailDefinable` (`definable_bitsRead`, `definable_treeRead`, `definable_isTable`); CI green (51874900226) |
| 01:30 | 9,380 | 495 | `TailActivate`: `exists_activate` (§5.3 step 1, activation at a ground height `L ≥ λ`); `TailLocalize` part 1 (`exists_forces_pure`, cones); CI green (51875704435) |
| 02:45 | 10,620 | 540 | `TailLocalize` parts 2-3: `cone_successor`, finite tuples `finZ`, combinatorial tables `CTab`, `ctab_generic`, `iter_keep_ctab` (Lemma `iteration` with a ground table on the branches at `F`) |
| 02:55 | 11,250 | 560 | `TailRoundExists`: `exists_round` (§5.3 steps 1-2: activation, bits read by a table, trees read in decreasing order); keep/activation monotonicity; CI green (51884889887), standard axioms |

## TailGeneric: where it stands (checkpoint 26 Dec, 00:05)

Target: the hypothesis `hgen` of `consistentWithZFC_of_parts` (`FinalIteration.lean`), i.e.
`TailGeneric (codingIn stage) x Y C c` for every real `x ∉ Zset`, obtained from WP1's
`TailForm.tailGeneric` (`TailDensity.lean`). A `TailForm` over the stage model `N_θ` needs:
`Q`, `H`, `TF`, `sys`, `Forces`, `tf_dense`, `tf_frozen`, `thin`, `generic_path`, `definable`.

**Done (main, CI green, standard axioms):**
- Iterand side: the iterand as a `FinTreeIteration` instance (`IterandFinTree.iterFinTree`),
  with the bounded test for `≤ₙ` and the finite narrowing `iterLeAt_narrowFin`.
- Fusion: `FinTree.treeIter_fusion_meet`, plus `treeIter_schedule(_generic)` for the dovetailing.
- Lemma `iteration`: `FinTree.TreeIterLocal.treeIter_keep_predense_finite` (`LocalFinite`).
- Reading a name below a fusion condition: `FinTree.treeIter_slalom` (`Slalom`). This is the
  template for the "Reading" paragraph of §5.3.
- Lemma `thin` at one coordinate: WP3's `IterandThin.thin_isCond` (wp3-s19 `20e1a34`, merging).
- From WP1: freezing (`TailFreeze`), the density argument (`TailDensity`), and
  `Projection.quotient_dense_of_dense` / `csIter_quotient_generic` for the tail forcing.

**On wip/wp2 only, CI red (51860560377), not merged:** `IterandLocalize.lean`, the `iterSpec`
instances of the last two results. Two name fixes are needed:
- `TreeIterLocal.TreeIterKeep` should be `TreeIterKeep` (it lives in `FinTree`, see
  `FinTree/FusionStage.lean`);
- add `open TransitiveModel` for `funsIn` / `powersetIn`.

**Next step: §5.3 table form (paper l. 737-812).** Define `TF q` (a condition with ground
tables) and prove density:
1. **Activation.** At round `n`, `treeIter_keep_predense_finite` on the initial segment gives a
   ground bound `L_i`; then restrict the tree at `i` to one stem of length `L_i`.
2. **Reading.** `treeIter_keep_predense_finite` reads the first `n+1` bits on `P_δ`. For each
   `i ∈ F_n`, in decreasing order, it reads the tree at `i` through height `n+1` on `P_i`.
3. **Limit.** `treeIter_fusion_meet` with `R n q :=` "round `n` done", which is monotone and
   definable as in `Slalom.lean`. The norm accounting uses `thin_isCond`-style estimates.
4. **Canonical evaluation and legal histories:** `sys q : FrozenData` (WP1's `TailFreeze`
   from the ground tables).

**Open interfaces:**
- `TF` must be `Definable1` over `M` for `quotient_dense_of_dense`, which gives `tf_dense` over
  `N_θ`.
- `Forces q' q T'` (the generic tail path goes through `T'`) and `generic_path` need the tail
  quotient's generic path as a `Path (sys q).I`.
- `thin` lifts `thin_isCond` coordinatewise over a prefix, as in the proof of Lemma `thin`.
- `definable` uses WP5's arithmetical `GoodThin` (`AssemblyRows.noHit_iff_rows`).

Split agreed with WP3: WP3 took Lemma `thin`; the table form (steps 1-4) is open.

## Table form, steps 1-2 (26 Dec, WP2 part of `TailGeneric`)

Split with WP3/WP3b (agreed 00:20): WP2 proves the round `exists_round`, WP3 the limit and the
canonical evaluation (steps 3-4) plus `Forces` / `generic_path`; WP3b writes `TailCone`
(`exists_through`, uniqueness) against the same statements.

| File | Content |
|---|---|
| `TailRound` | the statements: `PreP`, `ThroughC`, `OnBranch`, `IsTable`, `ReadsBy`, `HeightLe`, `BitsRead`, `TreeRead`, `StemNormOn`, `Activated` |
| `TailDefinable` | `definable_bitsRead`, `definable_treeRead`, `definable_isTable`, `coord_data`, `name_data` |
| `TailActivate` | `exists_activate` (step 1 at one coordinate) |
| `TailLocalize` | `exists_forces_pure`, `cone_successor`, `finZ` (finite sets of `M` as sets), `CTab`, `ctab_generic`, `iter_keep_ctab` (localization with a ground table) |
| `TailRoundExists` | `keep_trans`, `keep_mono`, `keep_of_apply_eq`, `activated_of_keep` (keeping level `≥ 4` keeps the activation), `bitsRead_mono`, `treeRead_mono`, `readsBy_of_ctab`, `exists_bits_step`, `exists_tree_step`, **`exists_round`** |

`exists_round` keeps level `n + 4` in every step (so that the activation survives) and lowers it
to `n` at the end; the trees are read from the largest coordinate down, because the
concatenation at `ξ` leaves the coordinates `≥ ξ` unchanged.

## Measured

- `IterandTree`: about 1,000 lines in about 30 minutes of writing plus local compiles,
  i.e. roughly 1,500-2,000 lines/hour for combinatorics with a clear paper proof.
- Table form (26 Dec, 00:05-02:55): about 3,400 lines in 2 h 50 min, i.e. about 1,200 lines/hour,
  limited by CI round trips (about 20 min each, no local builds of third-party code).
- Definability (the `IterandCode` layer) will be slower: every predicate needs a
  `DefinablePred` proof through `FilterMiller` `Term`s (`rdef`).

## Blockers and long poles

- The definability layer (S3, S4 inside the model) is done: `IterandPoset`, `IterandProper`.
- S6 (localization): finite slaloms are done (`FinTree.treeIter_slalom`, without the size bound). It is not needed by the final certificate: `FinalTheorem.consistentWithZFC_of_stages`
  asks for `Trap`, `Reflect`, `IsSlalom` and `SlalomIn` only.
- **Long pole: `TailGeneric`** (core `AssemblyStubs.lean`, assigned to WP2). It is the forcing
  half of Proposition `tail`: §5.3 (fusion of the iteration into table form with `θ` activated
  first), §6 (freezing the branches below `θ`), Lemma `thin`, and genericity through a dense set
  of the ground model (definable because `GoodThin` is arithmetical in the row codes,
  `AssemblyRows.noHit_iff_rows`). Two prerequisites outside WP2: the concrete `Coding` of a
  stage `N_θ` (WP3/WP1), against which `TailGeneric` must be proved, and WP5's `tableLemmaIn`.
  Estimated at several thousand lines. Plan:
  1. Lemma `one` for one iterand: **done** (`IterandFront.exists_reading`).
  2. Lemma `iteration` and the fusion of §5.3 for `csIterPoset`: **fusion done**. The
     iterand cannot instantiate topology-by-example's `TreeIteration`: `narrow` bounds colours by
     `width n` alone, and `test` wants `≤ₙ` as a pure `Δ₀` formula in `R, T, ω, finSeqs ω, n`.
     - `FinTree/*` ports its fusion chain (which never uses `narrow`) to `FinTreeIteration`,
       whose test may use four auxiliary parameters. Only `Basic`, `LocalUniform` and `LocalKeep`
       change; `FusionChoice`, `FusionSequence`, `ScheduleChoice` are imported unchanged.
     - `IterandFinTree.iterFinTree` is the instance, so `FinTree.treeIter_fusion_meet` and
       `FinTree.treeIter_schedule(_generic)` apply to the paper's iteration.
     - The narrowing and mixing files are ported too (`FinTree/Local*`, `FusionMix*`).
     - **Lemma `iteration` is done** as `FinTree.TreeIterLocal.treeIter_keep_predense_finite`.
       A predense `D ∈ M` below `p` narrows to `ran g` (with `g ∈ finSeqs D`), predense below
       some `q ≤ p` that keeps level `n` on a finite `F ⊆ dom p`. Take `D` to be the conditions
       deciding the name: the finite table is then `ran g` with the decisions attached.
     - **Next: §5.3 table form** (paper l. 737) via `FinTree.treeIter_fusion_meet`. Its step
       hypothesis `hs` is exactly `treeIter_keep_predense_finite`, applied to the conditions
       deciding the `n`-th digit of the name. This fixes `TF`, `sys` and `Forces` of WP1's
       `TailForm`:
       - `TF` must be `Definable1` over `M` for `Projection.quotient_dense_of_dense` (WP1, main
         `bd797d8`), which gives `tf_dense`;
       - `sys` comes from WP1's `TailFreeze`;
       - `thin` lifts WP3's `thin_isCond` (`IterandThin.lean`) coordinatewise, as in the proof of
         Lemma `thin`.

       `FinTree.treeIter_slalom` (`FinTree/Slalom.lean`) already reads a name for `f : ω → A`
       below a fusion condition, with these two lemmas. It is the template for reading the digits
       of `x` in table form; what is missing is the table structure (which branch prefixes decide
       which digit).
     - Lemma `thin` at one coordinate is done by WP3: `IterandThin.thin_isCond`, a thinning with
       loss `o(B_k)` of a condition is a condition, with no rate hypothesis (wp3-s19, `20e1a34`).
  3. Table form and freezing: canonical evaluation of the readings at each coordinate, as in
     §5.3 "The limit", and legal histories. Freezing below `θ` is WP1's core `TailFreeze`
     (`frozenSystem_freeze`), and the density argument is WP1's `TailDensity` (`TailForm`).
     The target statement is WP3's `TailInputs hG θ` (`FinalIteration.lean`).
  4. Lemma `thin` and the genericity argument, with WP5's `GoodThin` and `noHit_iff_rows`.
- No blockers.
