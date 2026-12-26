import Mathlib
import E1154.CTM.Definable.TableLemmaIn
import E1154.CTM.AssemblyQ

/-!
# Theorem 6 inside a transitive model, with a rational bucket ratio (WP3b)

The proof of `tableLemmaIn_of` (WP5) with the bucket ratio named as a rational number:
`P.q = 1 + (d - 2t)/(16 t)` for the rationals `d`, `t` of the setup. This is the form
`TableLemmaInQ` that the definable dense set of Proposition `tail` needs (`AssemblyQ.lean`).

Search record (26 Dec 2026): WP5's `Definable/TableLemmaIn` (`tableLemmaIn_of`, `finalTIn`,
`FinalTIn`) and core `Setup` (`Setup.q`, `Setup.δ`, `q_gt_one`) are used as they are.
-/

universe u

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller ForcingToolkit.CTM

namespace E1154.CTM

open E1154

noncomputable section

/-- **Theorem 6 inside the model**, rational form, given that final tables of coded tables are
coded. -/
theorem tableLemmaInQ_of (N : Set ZFSet.{u}) [TransitiveModel N] (hfin : FinalTIn N) :
    TableLemmaInQ (codingIn N) := by
  intro I _ _ _ ι i₀ hleast hidx T A R hT hR rate avoid C t hC ht ht1 c hc hct Y hY hYbox hdim
  obtain ⟨d, hd, hYd⟩ := hdim
  obtain ⟨F, hF⟩ := exists_selFn (N := N) (C := codeSet2.{u} Y) hY
  let P : Setup I := Setup.mk i₀ hleast T A R rate avoid C t (by exact_mod_cast hC)
    (by exact_mod_cast ht) (by exact_mod_cast ht1) c hct Y hYbox (selOf N F) (selOf_mem hF) d
    (by exact_mod_cast hd) {e | PlaneCodeIn N e} (fun e he hex => hYd e he hex)
  obtain ⟨E, hEp, hEa⟩ := exists_excData P ⟨C, rfl⟩ ⟨t, rfl⟩ ⟨d, rfl⟩
  have hrun : RunHyp ι N P E F := ⟨hEp, hEa, hT, hR, hc, hidx.1, hidx.2, hY, hF, rfl⟩
  obtain ⟨ℓ0, hG, -, hall⟩ := P.explicit
  obtain ⟨y, hy, N', -, hfinal⟩ := hall (planeCodeIn_excCode hrun ℓ0 hG)
  have hQ := Setup.finalT_side (max ℓ0 N')
  obtain ⟨hthin, hlo, hloss, j₁, hj⟩ := hfinal hQ
  have hq : (((1 + (d - 2 * t) / (16 * t) : ℚ)) : ℝ) = P.q := by
    show (((1 + (d - 2 * t) / (16 * t) : ℚ)) : ℝ) =
      1 + ((d : ℝ) - 2 * (t : ℝ)) / (16 * (t : ℝ))
    push_cast
    ring
  have hq1 : (1 : ℚ) < 1 + (d - 2 * t) / (16 * t) := by
    have h := P.q_gt_one
    rw [← hq] at h
    exact_mod_cast h
  refine ⟨P.finalT (P.Tstar ℓ0 hG) (max ℓ0 N') y hQ,
    hfin ι P E F hrun _ (real_Tstar hrun ℓ0 hG) _ y hy hQ,
    hthin, ⟨P.epsL, hlo, hloss⟩, y, hy, 1 + (d - 2 * t) / (16 * t), hq1, j₁, ?_⟩
  intro x hx j hj'
  rw [hq]
  exact hj x hx j hj'

/-- **Theorem 6 inside every transitive model**, rational form. -/
theorem tableLemmaInQ (N : Set ZFSet.{u}) [TransitiveModel N] : TableLemmaInQ (codingIn N) :=
  tableLemmaInQ_of N (finalTIn N)

/-- The form used by `Iterand.consistentWithZFC_of_renWang_tailQ`. -/
theorem tableLemmaInQ_ctm (N : CTM.{u}) : TableLemmaInQ (codingIn N.carrier) :=
  tableLemmaInQ N.carrier

end

end E1154.CTM
