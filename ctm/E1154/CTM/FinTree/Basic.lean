/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): the class `TreeIteration` of
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/Basic.lean` becomes
`FinTreeIteration`, in the namespace `TopologyByExample.Forcing.FinTree`. The fields `width` and
`narrow` are replaced by the finite form `narrowFin` (the fusion files use neither), and the
bounded test may use the auxiliary parameters `aux 0`, ..., `aux 3` from every transitive model
(`treeParams aux n R T`).
-/
module

public import TopologyByExample.Forcing.Iteration.CountableSupport
public import TopologyByExample.Forcing.Proper.CountableCover

/-!
# Uniform fusion and finite decisions in tree iterations

Each iterand comes with fusion orders (topology-by-example's version also bounds the number
of colours needed to narrow a predense antichain; this one does not). The uniform bounded formula for a
fusion comparison permits the same comparison in any later extension.
Instances are local to a particular iteration.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree

/-- Environment for the bounded formula testing preservation of a fusion level.
The first two variables stand for the two trees; the sixth to ninth are the auxiliary
parameters `aux 0`, ..., `aux 3`. -/
def treeParams (aux : ℕ → ZFSet.{u}) (n R T : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => R
  | 1 => T
  | 2 => ZFSet.omega
  | 3 => finSeqs ZFSet.omega
  | 4 => n
  | 5 => aux 0
  | 6 => aux 1
  | 7 => aux 2
  | _ => aux 3

/-- Data for an iteration of a fixed definable tree forcing along ω₂, with fusion orders whose
comparison is a bounded formula in auxiliary parameters from every ground model. This is
topology-by-example's `TreeIteration` with `narrowFin` in place of `width`/`narrow`. -/
class FinTreeIteration where
  /-- The countable support iteration. -/
  spec (M : CTM.{u}) : CSIterSpec M (aleph2In M.carrier)
  /-- Every iterand is proper. -/
  proper (M : CTM.{u}) : CSIterAllProper M (spec M)
  /-- Single-coordinate forcing. -/
  poset (N : Set ZFSet.{u}) [TransitiveModel N] : ForcingPoset N
  /-- Every stage of the iteration evaluates to the designated forcing. -/
  eval (M : CTM.{u}) {ξ : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier)
    {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (spec M) (ZFSet.mem_insert_of_mem _ hξ)) G) :
    (csIterStageQ M (spec M) hξ).eval hG = poset (M.extend _ hG).carrier
  /-- The n-th fusion comparison. -/
  leAt (N : Set ZFSet.{u}) [TransitiveModel N] (n R T : ZFSet.{u}) : Prop
  /-- Every fusion refinement is a refinement. -/
  le {N : Set ZFSet.{u}} [TransitiveModel N] {n R T : ZFSet.{u}} :
    leAt N n R T → (poset N).Le R T
  /-- A tree preserves each of its own levels. -/
  refl {N : Set ZFSet.{u}} [TransitiveModel N] {n T : ZFSet.{u}} :
    T ∈ (poset N).P → leAt N n T T
  /-- Auxiliary parameters of the test (only `aux 0`, ..., `aux 3` are used). -/
  aux : ℕ → ZFSet.{u}
  /-- The auxiliary parameters belong to every transitive model. -/
  aux_mem (N : Set ZFSet.{u}) [TransitiveModel N] (i : ℕ) : aux i ∈ N
  /-- Absolute test for a fusion comparison on two conditions. -/
  test : (ℕ → ZFSet.{u}) → Prop
  /-- The test uses only bounded quantifiers. -/
  pure : PureDelta0 test
  /-- Interpretation of the bounded test. -/
  test_iff {N : Set ZFSet.{u}} [TransitiveModel N] {n R T : ZFSet.{u}}
    (hr : R ∈ (poset N).P) (ht : T ∈ (poset N).P) :
    test (treeParams aux n R T) ↔ leAt N n R T
  /-- Internal fusion sequences have lower bounds. -/
  fusion {N : Set ZFSet.{u}} [TransitiveModel N] {s : ZFSet.{u}} (hs : s ∈ N)
    (hf : ZFSet.IsFunc ZFSet.omega (poset N).P s)
    (hd : ∀ n ∈ ZFSet.omega, leAt N n (apply s (insert n n)) (apply s n)) :
    ∃ T ∈ (poset N).P, ∀ n ∈ ZFSet.omega, leAt N n T (apply s n)
  /-- A refinement preserving level `n` is compatible with only finitely many members of a
  given antichain (topology-by-example's `narrow` bounds their colours by `width n`). -/
  narrowFin {N : Set ZFSet.{u}} [TransitiveModel N] {T A : ZFSet.{u}} (hT : T ∈ (poset N).P)
    (n : ℕ) (hA : A ∈ N) (ha : (poset N).IsAntichain A) :
    ∃ S, leAt N (zfNat n) S T ∧
      ∃ C ∈ N, IsFiniteIn N C ∧ ∀ a ∈ A, (poset N).Compat S a → a ∈ C

namespace FinTreeIteration

variable [FinTreeIteration.{u}]

/-- The standard countable covering lemma applies to every initial segment. -/
theorem countable_cover (M : CTM.{u}) {ξ A C : ZFSet.{u}}
    (hξ : ξ ∈ aleph2In M.carrier) {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (spec M) (ZFSet.mem_insert_of_mem _ hξ)) G)
    (hA : A ∈ M.carrier)
    (hC : C ∈ (M.extend _ hG).carrier) (hCA : C ⊆ A)
    (hc : IsCountableIn (M.extend _ hG).carrier C) :
    ∃ B ∈ M.carrier, IsCountableIn M.carrier B ∧ C ⊆ B :=
  proper_countable_cover M _ (csIter_isProper_of_shelahIH (spec M) _
    (csIter_shelah_extension _ (proper M) _)) hG hA hC hCA hc

end FinTreeIteration

end TopologyByExample.Forcing.FinTree
