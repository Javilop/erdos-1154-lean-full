import Mathlib
import E1154.CTM.Reals
import E1154.CTM.AssemblyUnion
import E1154.CTM.ZcodeIn

/-!
# Stubs of the forcing assembly on the Lean 4.37 side

Statements that WP3's reductions use and that another work package proves. Each placeholder proof
is marked with the owner, as `-- TODO(WPn)`, and is replaced later without changing the
statement.

* `lineCodeIn_zcode` (WP1): the codes `zcode S K` of the integer translates of `Z(S)`
  (`AssemblyUnion`) are arithmetical in the slalom `S`. So they belong to every transitive
  model that contains `S`. Proved by WP1 (`zcodeIn`, `E1154.CTM.ZcodeIn`).

## Search record

New statement about this paper's codes. Nothing to reuse.
-/

universe u

namespace E1154.CTM

open TopologyByExample.Forcing

/-- The codes of the integer translates of `Z(S)` belong to every model containing `S`. -/
theorem lineCodeIn_zcode {N : Set ZFSet.{u}} [TransitiveModel N] {S : ℕ → Finset ℕ}
    (hS : SlalomIn N S) (K : ℕ) : LineCodeIn N (zcode S K) :=
  zcodeIn hS K

end E1154.CTM
