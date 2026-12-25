import Mathlib
import E1154.Numbers

/-!
# Theorem 6 with explicit witnesses

For the internal-model route the witnesses of the table lemma must be explicit terms built
from the data of the setup, so that they can be computed inside an intermediate model:

* the exception code is `P.excCode ℓ0 hG`, of exponent `P.d` (`excCode_exp`);
* for any parameter `y ∈ Y` that avoids the exception code from level `N` on, the final tables
  are `P.finalT (P.Tstar ℓ0 hG) (max ℓ0 N) y hQ`; they thin `P.T` with loss `P.epsL` and are
  never hit after a cutoff (`explicit_all`).

The choices made along the way are data or canonical: the selector `P.sel`, the essential
dependency lists (`mem_deps_iff`, `mem_digitDeps_iff`), the least-code rules of the game
(`avoidSubR_eq_least`, `avoidReqR_eq_least`), the activated indices (`mem_Fk`), the least
stabilisation times (`stop`), and the stabilized tables and lists as eventual values
(`Tstar_offer_eq_iff`, `Lfin_eq_iff`). The only remaining choices are in proofs.

`tableLemma_rel` is Theorem 6 relative to a set of available codes; `tableLemma` is its
instance with every code available and a selector by choice.
-/

namespace E1154

open Erdos1154

noncomputable section

namespace Setup

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (P : Setup I)

/-- **Theorem 6, explicit form for every good parameter.** There is a level `ℓ0` from which
all groups are good, such that the exception code has exponent `d` and, for every parameter
`y ∈ Y` avoiding it from level `N` on, the explicit final tables work. -/
theorem explicit_all : ∃ ℓ0, ∃ hG : ∀ ℓ ≥ ℓ0, P.Good ℓ, HasExponent (P.excCode ℓ0 hG) P.d ∧
    ∀ y ∈ P.Y, ∀ N : ℕ, (∀ n ≥ N, ∀ Qd ∈ P.excCode ℓ0 hG n, y ∉ cell2 n Qd) →
      ∀ hQ : ∀ k ≥ max ℓ0 N, 2 * k ≤ Qk k,
        let T' := P.finalT (P.Tstar ℓ0 hG) (max ℓ0 N) y hQ
        Thinning P.T T' ∧ LittleO P.epsL ∧ LossBound P.T T' P.epsL ∧
          ∃ j₁, ∀ x, T'.Legal x → ∀ j ≥ j₁, ¬ HitTest P.R P.q P.C P.c y x j := by
  obtain ⟨ℓ0, hG, hcnt, hMark⟩ := P.good_eventually
  refine ⟨ℓ0, hG, P.excCode_exp ℓ0 hG hMark hcnt, fun y hy N hN hQ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := P.final_props ℓ0 hG P.Jb_spec y hy N hN hQ
  exact ⟨h1, P.littleO_epsL, h2, h3⟩

/-- **Theorem 6, explicit form.** If the exception code is available, some parameter of `Y`
avoids it from some level `N` on, and the explicit final tables work for it. -/
theorem explicit : ∃ ℓ0, ∃ hG : ∀ ℓ ≥ ℓ0, P.Good ℓ, HasExponent (P.excCode ℓ0 hG) P.d ∧
    (P.excCode ℓ0 hG ∈ P.codes → ∃ y ∈ P.Y, ∃ N : ℕ,
      (∀ n ≥ N, ∀ Qd ∈ P.excCode ℓ0 hG n, y ∉ cell2 n Qd) ∧
      ∀ hQ : ∀ k ≥ max ℓ0 N, 2 * k ≤ Qk k,
        let T' := P.finalT (P.Tstar ℓ0 hG) (max ℓ0 N) y hQ
        Thinning P.T T' ∧ LittleO P.epsL ∧ LossBound P.T T' P.epsL ∧
          ∃ j₁, ∀ x, T'.Legal x → ∀ j ≥ j₁, ¬ HitTest P.R P.q P.C P.c y x j) := by
  obtain ⟨ℓ0, hG, hexp, hall⟩ := P.explicit_all
  refine ⟨ℓ0, hG, hexp, fun hcodes => ?_⟩
  obtain ⟨y, hyY, hyL⟩ := Set.not_subset.mp (P.hYd _ hcodes hexp)
  have hyL' : ∃ N, ∀ n ≥ N, ∀ Qd ∈ P.excCode ℓ0 hG n, y ∉ cell2 n Qd := by
    by_contra hc
    push Not at hc
    exact hyL hc
  obtain ⟨N, hN⟩ := hyL'
  exact ⟨y, hyY, N, hN, hall y hyY N hN⟩

/-- The side condition of the final tables holds at every level (`two_le_Qk`). -/
theorem finalT_side (ℓ1 : ℕ) : ∀ k ≥ ℓ1, 2 * k ≤ Qk k := fun k _ => two_le_Qk k

end Setup

/-- **Theorem 6 relative to the available codes**: if every exception code of the setup is
available, the conclusion of `TableLemma` holds. -/
theorem tableLemma_rel {I : Type} [LinearOrder I] [WellFoundedLT I] (P : Setup I)
    (hcodes : ∀ ℓ0 (hG : ∀ ℓ ≥ ℓ0, P.Good ℓ), P.excCode ℓ0 hG ∈ P.codes) :
    ∃ y ∈ P.Y, ∃ T' : Tables I, Thinning P.T T' ∧ (∃ ε, LittleO ε ∧ LossBound P.T T' ε) ∧
      ∃ q > (1 : ℝ), ∃ j₁, ∀ x, T'.Legal x → ∀ j ≥ j₁, ¬ HitTest P.R q P.C P.c y x j :=
  P.main hcodes

end

end E1154
