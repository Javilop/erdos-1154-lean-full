import E1154.CTM.TailRoundExists
import E1154.CTM.TailCone

/-!
# Conditions in table form: the ground tables of a fusion condition (WP3b, for `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 "Fusion and tables", l. 737-812): below a
fusion condition `q`, the trees at the coordinates `ξ ≥ θ` of its support are read through every
height by finite ground tables on the branches at earlier coordinates, the bits of the named real
are read by finite ground tables, and every tail coordinate is activated, with at most `k + 1`
coordinates active at level `k`.

`ValidW M hβ τ θ q TT BT LT` fixes these tables as members of `M`:

* `TT` is a function on the pairs `(ξ, h)`, `ξ` a tail coordinate of `q`, `h ∈ ω`; its value is a
  pair `(F, tab)` with `F ⊆ dom q ∩ ξ` finite and `tab` reading the nodes of height `≤ h` of the
  tree at `ξ` below `restrict q ξ` (WP2's `ReadsBy`, as in `TreeRead` with the table fixed);
* `BT` is a function on `ω`; its value at `j` is a pair `(F, tab)` with `F ⊆ dom q` finite and
  `tab` reading the first `j + 1` bits of `τ` below `q` (as in `BitsRead`);
* `LT` is an injective function on the tail coordinates of `q` with values in `ω`, and `q` is
  activated at `ξ` at height `LT ξ` (WP2's `Activated`). Injectivity gives the bound on active
  coordinates of core `Activation.few`.

The density of these conditions is the limit of the fusion (§5.3 step 3, with WP2's
`exists_round`); the canonical evaluation (step 4) reads the frozen tail system off `TT`, `BT`,
`LT` and the stage filter (`TailSys`).

Search record (26 Dec 2026): WP2's `TailRound` (`ReadsBy`, `HeightLe`, `Activated`, `PreP`) and
`TailDefinable` (`treeRead_forces`, `bitsRead_forces`, `activated_forces`) are the statements
used; nothing else to reuse. New: the predicate below.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel FilterMiller

variable (M : CTM.{u}) {β : ZFSet.{u}} (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

/-- The tail coordinates of `q` from `θ` on. -/
def IsTailOf (θ q ξ : ZFSet.{u}) : Prop := ξ ∈ dom q ∧ θ ⊆ ξ

/-- The tree table at `(ξ, h)`: `F ⊆ dom q ∩ ξ` and `tab` reads the nodes of height `≤ h` of the
tree at `ξ` below `restrict q ξ`. -/
def TreeTab (q ξ h F tab : ZFSet.{u}) : Prop :=
  F ⊆ dom q ∧ F.toSet.Finite ∧ ∃ hξ : ξ ∈ aleph2In M.carrier, F ⊆ ξ ∧
    ReadsBy M (PreP M hξ) (restrict q ξ) F tab
      (fun G x ↦ ∀ y, HeightLe h y → (y ∈ val G (apply q ξ) ↔ y ∈ x))

/-- The bits table at `j`: `F ⊆ dom q` and `tab` reads the first `j + 1` bits of `τ` below `q`. -/
def BitsTab (τ q j F tab : ZFSet.{u}) : Prop :=
  F ⊆ dom q ∧ F.toSet.Finite ∧ ReadsBy M (csIterPoset M (iterSpec M) hβ) q F tab
    (fun G w ↦ ∀ k ∈ insert j j, ZFSet.pair k (apply w k) ∈ val G τ)

/-- **A condition with its ground tables.** -/
def ValidW (τ θ q TT BT LT : ZFSet.{u}) : Prop :=
  q ∈ (csIterPoset M (iterSpec M) hβ).P ∧ θ ∈ dom q ∧
    TT ∈ M.carrier ∧ BT ∈ M.carrier ∧ LT ∈ M.carrier ∧
    IsFunction TT ∧ IsFunction BT ∧ IsFunction LT ∧
    (∀ ξ, IsTailOf θ q ξ → ∀ h ∈ ZFSet.omega.{u}, ZFSet.pair ξ h ∈ dom TT ∧
      ∃ F tab, apply TT (ZFSet.pair ξ h) = ZFSet.pair F tab ∧ TreeTab M q ξ h F tab) ∧
    (∀ j ∈ ZFSet.omega.{u}, j ∈ dom BT ∧
      ∃ F tab, apply BT j = ZFSet.pair F tab ∧ BitsTab M hβ τ q j F tab) ∧
    (∀ ξ, IsTailOf θ q ξ → ξ ∈ dom LT ∧ apply LT ξ ∈ ZFSet.omega.{u} ∧
      ∃ hξ : ξ ∈ aleph2In M.carrier, Activated M hξ (apply LT ξ) q) ∧
    (∀ ξ ξ', IsTailOf θ q ξ → IsTailOf θ q ξ' → apply LT ξ = apply LT ξ' → ξ = ξ')

end E1154.CTM.Iterand
