import Mathlib
import E1154.CTM.Definable.ArithBridge
import E1154.CTM.CodedStep
import E1154.CTM.RealsArith

/-!
# The run of the process inside a transitive model (WP5)

The coded step of the run (`CodedStep`) is uniformly arithmetical. Through WP1's bridge
(`arith_definable`, `arith_real`), every state of the run, packed as a set of numbers, is a real
of the model, and the whole run is a single real of the model.

This first part converts the codes of WP1 (`realCode`, `lineGraph`) into the oracles of the
coded tests (`IsCutCode`, line graph oracle).

Search record (25 Dec 2026): WP1 `RealsArith` (`rd_realCode`, `pair_mem_flat`, `rd_st_flat`)
used as they are. New.
-/

universe u

namespace E1154.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller ForcingToolkit.CTM

/-- The code of a real of WP1 is a dyadic cut oracle. -/
theorem isCutCode_rd_realCode (x : ℝ) : IsCutCode (rd ℕ (realCode.{u} x)) x := by
  intro a b n
  rw [rd_realCode, pair_mem_flat]
  rfl

/-- The graph of a line code of WP1 is the line graph oracle. -/
theorem lineGraph_oracle (c : LineCode) (n ia ib : ℕ) :
    Nat.pair n (Nat.pair ia ib) ∈ rd ℕ (st.{u} (lineGraph c)) ↔ ((ia : ℤ) - ib) ∈ c n := by
  rw [rd_st_flat, pair_mem_flat]
  rfl

end E1154.CTM
