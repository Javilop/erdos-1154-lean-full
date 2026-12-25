import E1154.CTM.IterandFinTree
import E1154.CTM.FinTree.Slalom

/-!
# Finite localization and finite slaloms for the paper's iteration (WP2)

The generic results of `E1154/CTM/FinTree/LocalFinite.lean` and `E1154/CTM/FinTree/Slalom.lean`
for the countable support iteration `csIterPoset M (iterSpec M)`, through the instance
`Iterand.iterFinTree`:

* `iter_keep_predense_finite`: Lemma `iteration` of the paper (l. 693). A predense set below `p`
  narrows to a finite predense subset (the range of a finite sequence) below some `q ≤ p` that
  keeps level `n` at the finitely many coordinates of `F`.
* `iter_slalom`: every `f : ω → A` of the extension (with `A ∈ M`) lies in a ground slalom with
  finite slices (S6, localization, without a size bound).

Reuse search (25 Dec 2026): both are instances of the generic `FinTree` statements; nothing new
is proved here.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel

attribute [local instance] iterFinTree

/-- Lemma `iteration` for the paper's iteration. -/
theorem iter_keep_predense_finite (M : CTM.{u}) {β p D : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hp : p ∈ (csIterPoset M (iterSpec M) hβ).P)
    (n : ℕ) (F : Finset ZFSet.{u}) (hF : ∀ ξ ∈ F, ξ ∈ dom p)
    (hD : D ∈ M.carrier) (hd : IsPredenseBelow (csIterPoset M (iterSpec M) hβ) D p) :
    ∃ q, (csIterPoset M (iterSpec M) hβ).Le q p ∧
      (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ F →
        TreeIterKeep M hξ (zfNat.{u} n) q p) ∧
      ∃ g ∈ finSeqs D, IsPredenseBelow (csIterPoset M (iterSpec M) hβ) (ran g) q :=
  TreeIterLocal.treeIter_keep_predense_finite M hβ hp n F hF hD hd

/-- Finite slaloms for the paper's iteration. -/
theorem iter_slalom (M : CTM.{u}) {β : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (iterSpec M) hβ) G) {A f : ZFSet.{u}}
    (hA : A ∈ M.carrier)
    (hf : f ∈ funsIn (M.extend (csIterPoset M (iterSpec M) hβ) hG).carrier ZFSet.omega.{u} A) :
    ∃ Sl ∈ funsIn M.carrier ZFSet.omega.{u} (powersetIn M.carrier A),
      ∀ k : ℕ, apply f (zfNat.{u} k) ∈ apply Sl (zfNat.{u} k) ∧
        (apply Sl (zfNat.{u} k)).toSet.Finite :=
  treeIter_slalom M hβ hG hA hf

end E1154.CTM.Iterand
