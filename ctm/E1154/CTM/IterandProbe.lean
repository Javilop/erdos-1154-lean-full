import TopologyByExample.Forcing.BoundedQSet.Formula
import TopologyByExample.Forcing.ProperIteration.Iterands
import TopologyByExample.Forcing.ProperIteration.ChainCondition
import TopologyByExample.Forcing.ProperIteration.Continuum
import TopologyByExample.Forcing.Proper.Basic
import TopologyByExample.Forcing.FilterMiller.Calculus
import TopologyByExample.Forcing.FiniteNorm.Poset

/-!
# WP2 probe: the parts of topology-by-example the iterand relies on

Search record (25 Dec 2026, `gh api` reads of DRMacIver/topology-by-example@bc1c08a):
the route from a definable iterand to the `ℵ₂`-chain condition and `𝔠 = ℵ₂` is

* `BoundedQSet.Described` / `Described.spec` / `Described.supplies_spec`
  (`Forcing/BoundedQSet/Formula.lean`): a poset given by one bounded formula in every
  transitive `N ⊇ M` is the iterand of a countable support iteration of length `ω₂`;
* `ProperIteration.isPicIn_of_countable` (`Forcing/ProperIteration/Pic.lean`): a proper poset with
  hereditarily countable conditions satisfies Shelah's isomorphism condition;
* `ProperIteration.AllPic.aleph2CC`, `AllPic.alephNatIn_eq`, `AllPic.continuumEqAleph2In`
  (`Forcing/ProperIteration/Stages.lean`, `Continuum.lean`);
* `isProperIn_of_isAxiomA` (`Forcing/Proper/Basic.lean`): Axiom A implies properness.

This file only states these interfaces as `example`s, so that an upstream change is caught at the
pinned commit before the iterand modules use them. It proves nothing new.
-/

universe u

namespace E1154.CTM.Probe

open TopologyByExample.Forcing TopologyByExample.Forcing.ProperIteration
open TopologyByExample.Forcing.BoundedQSet TransitiveModel

/-- A poset described by a formula is the iterand of a length-`ω₂` iteration, and properties that
hold in every larger model are supplied by it. -/
example {M : CTM.{u}} (E : Described M.carrier) {b : ZFSet.{u}} (hb : b ∈ M.carrier)
    {Φ : ∀ N : CTM.{u}, ForcingPoset N.carrier → Prop}
    (h : ∀ (N : CTM.{u}) (hN : M.carrier ⊆ N.carrier) {c g : ZFSet.{u}} (hc : c ∈ N.carrier)
      (hg : g ∈ N.carrier), Φ N (E.poset N.carrier hN hc hg)) :
    Supplies (E.spec hb) Φ :=
  E.supplies_spec hb h

/-- The isomorphism condition for proper posets with hereditarily countable conditions. -/
example {V : Set ZFSet.{u}} [TransitiveModel V] {Q : ForcingPoset V} (hQ : IsProperIn V Q)
    (hc : Q.P ⊆ heredCardLtIn V (aleph1In V)) : IsPicIn V Q :=
  isPicIn_of_countable hQ hc

/-- Axiom A implies properness. -/
example {V : Set ZFSet.{u}} [TransitiveModel V] (Q : ForcingPoset V) (h : IsAxiomAIn V Q) :
    IsProperIn V Q :=
  isProperIn_of_isAxiomA Q h

/-- The chain condition, the preservation of alephs and `𝔠 = ℵ₂` from the isomorphism condition
over a model of `CH`. -/
example {M : CTM.{u}} {spec : CSIterSpec M (aleph2In M.carrier)} (hAll : AllPic spec)
    (hCH : CHIn M.carrier) {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M spec (ZFSet.mem_insert _ _)) G)
    (hr : ∀ α ∈ aleph2In M.carrier, ∃ β ∈ aleph2In M.carrier, α ⊆ β ∧ AddsRealAt spec β) :
    HasAleph2CC M.carrier (csIterPoset M spec (ZFSet.mem_insert _ _)) ∧
      (∀ n, alephNatIn (M.extend _ hG).carrier n = alephNatIn M.carrier n) ∧
      ContinuumEqAleph2In (M.extend _ hG).carrier :=
  ⟨hAll.aleph2CC hCH, hAll.alephNatIn_eq hCH hG, hAll.continuumEqAleph2In hCH hG hr⟩

end E1154.CTM.Probe
