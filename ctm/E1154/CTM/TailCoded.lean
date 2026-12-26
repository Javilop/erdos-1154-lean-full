import E1154.CTM.RowCodeGen
import E1154.CTM.CodedGood
import E1154.CTM.CodedCanon
import E1154.CTM.CanonReading

/-!
# The coded tail (WP3b): entry point of the core coding files under the CTM toolchain

The tail table of Proposition `tail` is coded in a model through its row codes. The core files
imported here are Mathlib-only and also build in `core/`:

* `RowCodeGen`: row and digit codes through the canonical paths of functional pieces;
* `CodedGood`: the clauses of `GoodThinQ` on row codes (`thinC_iff`, `lossC_iff`, `noHitC_iff`);
* `CodedCanon`: the row code of the canonical tables (`rowCode_canon_iff`);
* `CanonReading`: the reading by bit tables with the exclusion of words
  (`avoidWords_avoidReading`, `digitCode_avoid_iff`).

This module makes the default target of `ctm/` build them; `TailTable` imports it.

Search record (26 Dec 2026): import glue only, no content.
-/
