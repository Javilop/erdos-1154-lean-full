import Presentation
import ReflectRow
import LongModels
import Reading
import Intermediate
import E1154.Main

/-!
# Smoke test: the #1154 development next to InfinitaryCombinatorics

This file only checks that the pinned countable-support iteration API builds
together with the Mathlib-style #1154 development (same Lean 4.36.0 and Mathlib
`fc4f59e`). The names below are the entry points planned for the hypotheses
`Stages.TailPrinciple` and `Stages.Reflection`:

* `Definable.Presentation.iteration` — plug a definable iterand into the
  ω₂-length countable-support iteration over a CH ground;
* `reflect_row` — stationary reflection of rows (for Lemma 12);
* `read_reals` — reading a real at an earlier stage (for Lemma 8);
* `prefix_model` — the intermediate extensions `V[G_θ]`;
* `ch_ground` — a countable ground model of CH.
-/

open InfinitaryCombinatorics.CountableSupport in
#check @Definable.Presentation.iteration
open InfinitaryCombinatorics.CountableSupport in
#check @reflect_row
open InfinitaryCombinatorics.CountableSupport in
#check @read_reals
open InfinitaryCombinatorics.CountableSupport in
#check @prefix_model
open InfinitaryCombinatorics.CountableSupport in
#check @ch_ground
#check @E1154.tableLemma
#check @E1154.erdos1154_conditional
