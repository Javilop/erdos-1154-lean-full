import E1154.CTM.TailValid
import E1154.CTM.TailSysComb

/-!
# The raw tail data of a condition with ground tables (WP3b, for `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 step 4, §6): the tail tables of a condition
`q` in table form are the canonical evaluation of its ground tables (`ValidW`, `TailValid.lean`),
with the requirements at the coordinates below the stage `θ` frozen to their generic values.

Here the ground tables `TT` (trees), `BT` (bits) and `LT` (activation heights) are turned into
the raw oracles of core `TailRaw` (`TailRawD` of `TailSysComb.lean`), through a numbering
`e : ZFSet → ℕ` of the support of `q` with inverse `pre` on its image:

* `reqSet e F f`: the requirement codes `⟪e ξ, code of f(ξ)⟫` of an entry `f` of a table on `F`;
* `wR`, `wLv`, `wAent`, `wAval`, `wBent`, `wBbit`: tail codes, heights, tree entries and values,
  bit entries and bits;
* `frozenW K θ q e`: the frozen requirements, the generic nodes of `K` at the coordinates of `q`
  below `θ`;
* `rawW`: the raw data.

Search record (26 Dec 2026): `TailValid` (`ValidW`, `TreeTab`, `BitsTab`), WP2's `TailRound`
(`ReadsBy`, `ThroughC`, `OnBranch`), core `TailRaw` (`RawReqList`, `RawValList`, `RawBitList`),
`TailSysComb` (`TailRawD`). New: everything below.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel FilterMiller

variable (M : CTM.{u})

/-- The requirement codes of an entry `f` of a table on `F`. -/
def reqSet (e : ZFSet.{u} → ℕ) (F f : ZFSet.{u}) : Set ℕ :=
  {m | ∃ ξ ∈ F, m = Nat.pair (e ξ) (nt (apply f ξ))}

/-- The codes of the tail coordinates. -/
def wR (θ q : ZFSet.{u}) (e : ZFSet.{u} → ℕ) : Set ℕ := {c | ∃ ξ, IsTailOf θ q ξ ∧ c = e ξ}

/-- The activation heights, on codes. -/
noncomputable def wLv (LT : ZFSet.{u}) (pre : ℕ → ZFSet.{u}) (c : ℕ) : ℕ := nt (apply LT (pre c))

/-- The tree entries: `⟪⟪e ξ, h⟫, n⟫` for an entry of the table of `ξ` at height `h` with
requirement code `n`. -/
def wAent (θ q TT : ZFSet.{u}) (e : ZFSet.{u} → ℕ) : Set ℕ :=
  {m | ∃ ξ, IsTailOf θ q ξ ∧ ∃ h : ℕ, ∃ F tab, apply TT (ZFSet.pair ξ (zfNat h)) = ZFSet.pair F tab ∧
    ∃ f ∈ dom tab, ∃ n : ℕ, (↑(fdec n) : Set ℕ) = reqSet e F f ∧
      m = Nat.pair (Nat.pair (e ξ) h) n}

/-- The values of the tree entries: `⟪⟪⟪e ξ, h⟫, n⟫, encode t⟫` for the nodes `t` of the value. -/
def wAval (θ q TT : ZFSet.{u}) (e : ZFSet.{u} → ℕ) : Set ℕ :=
  {m | ∃ ξ, IsTailOf θ q ξ ∧ ∃ h : ℕ, ∃ F tab, apply TT (ZFSet.pair ξ (zfNat h)) = ZFSet.pair F tab ∧
    ∃ f ∈ dom tab, ∃ n : ℕ, (↑(fdec n) : Set ℕ) = reqSet e F f ∧
      ∃ t : List ℕ, en t ∈ apply tab f ∧
        m = Nat.pair (Nat.pair (Nat.pair (e ξ) h) n) (Encodable.encode t)}

/-- The bit entries: `⟪j, n⟫` for an entry of the table of the first `j + 1` bits. -/
def wBent (BT : ZFSet.{u}) (e : ZFSet.{u} → ℕ) : Set ℕ :=
  {m | ∃ j : ℕ, ∃ F tab, apply BT (zfNat j) = ZFSet.pair F tab ∧
    ∃ f ∈ dom tab, ∃ n : ℕ, (↑(fdec n) : Set ℕ) = reqSet e F f ∧ m = Nat.pair j n}

/-- The bits: `⟪⟪j, n⟫, ⟪k, 1⟫⟫` when bit `k ≤ j` of the entry is `1`. -/
def wBbit (BT : ZFSet.{u}) (e : ZFSet.{u} → ℕ) : Set ℕ :=
  {m | ∃ j : ℕ, ∃ F tab, apply BT (zfNat j) = ZFSet.pair F tab ∧
    ∃ f ∈ dom tab, ∃ n : ℕ, (↑(fdec n) : Set ℕ) = reqSet e F f ∧
      ∃ k ≤ j, apply (apply tab f) (zfNat k) = zfNat 1 ∧
        m = Nat.pair (Nat.pair j n) (Nat.pair k 1)}

/-- The frozen requirements: the nodes of `K` at the coordinates of `q` below `θ`. -/
def frozenW (K : Set ZFSet.{u}) (θ q : ZFSet.{u}) (e : ZFSet.{u} → ℕ) : Set ℕ :=
  {m | ∃ η ∈ dom q, η ∈ θ ∧ ∃ hη : η ∈ aleph2In M.carrier, ∃ s : List ℕ,
    (∃ r ∈ K, ThroughC M hη r (en s)) ∧ m = Nat.pair (e η) (Encodable.encode s)}

/-- **The raw tail data** of the ground tables, with given frozen requirements and bits. -/
noncomputable def rawW (θ q TT LT : ZFSet.{u}) (e : ZFSet.{u} → ℕ) (pre : ℕ → ZFSet.{u})
    (Bfz Bent Bbit : Set ℕ) : TailRawD.{u} where
  R := wR θ q e
  pre := pre
  c₀ := e θ
  Lv := wLv LT pre
  Aent := wAent θ q TT e
  Aval := wAval θ q TT e
  Bfz := Bfz
  Bent := Bent
  Bbit := Bbit

end E1154.CTM.Iterand
