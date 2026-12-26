import E1154.CTM.TailGuard
import E1154.CTM.TailThin

/-!
# The trees of core `TailGuard` are the trees of `TailThin` (WP3b, for `TailGeneric`)

Core `TailGuard` cannot import this ctm file's `TailThin`, so it restates `rowPath` and
`coordTree` as `rowPathC` and `coordTreeC`, with the same definitions. They are the same
functions (`rowPathC_eq`, `coordTreeC_eq`, by `rfl`), so the coded tree of
`TailGuard.coordC_iff` is the tree of Lemma `thin` for tables (`TailThin.coordTree_thin`):
`coordC_iff_coordTree`, `guardC_iff_coordTree`. This file also makes the ctm build compile
`TailGuard` (core modules are built when a ctm file imports them).

Search record (26 Dec 2026): core `TailGuard` (`rowPathC`, `coordTreeC`, `coordC_iff`,
`guardC_iff`), ctm `TailThin` (`rowPath`, `coordTree`). New.
-/

namespace E1154.CTM.Iterand

open Erdos1154 E1154

/-- Core's copy of `rowPath` is `rowPath`. -/
theorem rowPathC_eq : @rowPathC = @rowPath := rfl

/-- Core's copy of `coordTree` is `coordTree`. -/
theorem coordTreeC_eq : @coordTreeC = @coordTree := rfl

/-- **The tree read off the decoded tables, on codes**, with ctm's `coordTree`. -/
theorem coordC_iff_coordTree {I : Type} [LinearOrder I] (ι : I ↪ ℕ) {O : Oracle}
    {X Y : Set ℕ} (hO5 : ∀ η ξ : I, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (hO7 : O 7 = X) (hO16 : O 16 = Y) (η : I) (t : ℕ) :
    CoordC O (ι η) t ↔ rawNode t ∈ coordTree fcode (decodeTables ι X) η (pathOfY ι Y) :=
  coordC_iff ι hO5 hO6 hO7 hO16 η t

/-- **The guard on codes**, with ctm's `coordTree`. -/
theorem guardC_iff_coordTree {I : Type} [LinearOrder I] [WellFoundedLT I] (ι : I ↪ ℕ)
    {O : Oracle} {X Y : Set ℕ} (L : I → ℕ)
    (few : ∀ k, ∃ F : Finset I, (∀ i, L i ≤ k → i ∈ F) ∧ F.card ≤ k + 1)
    {Aent Aval Bfz : Set ℕ} (hA : ∀ c h, {n | Nat.pair (Nat.pair c h) n ∈ Aent}.Finite)
    (hO5 : ∀ η ξ, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ) (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, ι ξ = m)
    (hO9 : ∀ ξ l, Nat.pair (ι ξ) l ∈ O 9 ↔ L ξ = l) (hO11 : O 11 = Aent) (hO12 : O 12 = Aval)
    (hO13 : O 13 = Bfz) (hO7 : O 7 = X) (hO16 : O 16 = Y) (η : I) (t : ℕ) :
    GuardC O (ι η, t) ↔
      ((X = rowCode ι (decodeTables ι X) ∧
        Thinning (canonTables fcode (rawCanon ι L few Aent Aval Bfz hA)) (decodeTables ι X) ∧
        ∃ ε, LittleO ε ∧ LossBound (canonTables fcode (rawCanon ι L few Aent Aval Bfz hA))
          (decodeTables ι X) ε) ∧
        ∀ ν : Move I, ν.1 < η → pathOfY ι Y ν ∈ (decodeTables ι X).offer ν (pathOfY ι Y)) →
      rawNode t ∈ coordTree fcode (decodeTables ι X) η (pathOfY ι Y) :=
  guardC_iff ι L few hA hO5 hO6 hO9 hO11 hO12 hO13 hO7 hO16 η t

end E1154.CTM.Iterand
