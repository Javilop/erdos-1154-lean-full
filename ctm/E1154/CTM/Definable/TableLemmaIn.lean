import Mathlib
import E1154.CTM.Definable.FinalIn
import E1154.CTM.Definable.CodingIn
import E1154.CTM.ExcDataPrim
import E1154.CTM.CodedFinalT
import E1154.Explicit

/-!
# Theorem 6 inside a transitive model (WP5): `tableLemmaIn`

The setup of the ambient proof is built from the data coded in `N`:
- the selector is `selOf N F` for a selector `F ∈ N` on the subsets of `codeSet2 Y` in `N`;
- the available plane codes are those of `N`;
- the numeric data are primitive recursive (`exists_excData`, WP3).

The explicit form of the ambient Theorem 6 (`Setup.explicit`) gives the exception code and the
final tables as explicit terms. The exception code is a plane code of `N`
(`planeCodeIn_excCode`), so some parameter of `Y` avoids it. The final tables are coded in `N`
by the stabilized tables (`real_Tstar`) and the arithmetical row code of the final tables
(WP3's `finalRowC_iff`, `arith_finalRowC`; `finalTIn`).

Search record (25 Dec 2026): core `Explicit` (`Setup.explicit`, `finalT_side`), `Setup`
(`q_gt_one`), WP3 `AssemblyStubs` (`TableLemmaIn`, `GoodThin`), WP3 `CodingIn` (`codingIn`),
WP3 `ExcDataPrim` (`exists_excData`), WP3 `CodedFinalT`, topology-by-example `real_rd`,
WP5 `RunIn`, `FinalIn`. The rest is glue.
-/

universe u

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller ForcingToolkit.CTM

namespace E1154.CTM

open E1154

noncomputable section

/-- The final tables built from tables coded in `N` are coded in `N`. -/
def FinalTIn (N : Set ZFSet.{u}) [TransitiveModel N] : Prop :=
  ∀ {I : Type} [LinearOrder I] [WellFoundedLT I] (ι : I ↪ ℕ) (P : Setup I) (E : ExcData)
    (F : ZFSet.{u}), RunHyp ι N P E F → ∀ Ts : Tables I, Real N (rowCode ι Ts) →
      ∀ (ℓ1 : ℕ) (y : ℝ × ℝ), y ∈ P.Y → ∀ hQ : ∀ k ≥ ℓ1, 2 * k ≤ Qk k,
        Real N (rowCode ι (P.finalT Ts ℓ1 y hQ))

/-- **Theorem 6 inside the model**, given that final tables of coded tables are coded. -/
theorem tableLemmaIn_of (N : Set ZFSet.{u}) [TransitiveModel N] (hfin : FinalTIn N) :
    TableLemmaIn (codingIn N) := by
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
  exact ⟨P.finalT (P.Tstar ℓ0 hG) (max ℓ0 N') y hQ,
    hfin ι P E F hrun _ (real_Tstar hrun ℓ0 hG) _ y hy hQ,
    hthin, ⟨P.epsL, hlo, hloss⟩, y, hy, P.q, P.q_gt_one, j₁, hj⟩

/-- **The final tables of coded tables are coded** (WP3's `CodedFinalT`). -/
theorem finalTIn (N : Set ZFSet.{u}) [TransitiveModel N] : FinalTIn N := by
  intro I _ _ ι P E F h Ts hTs ℓ1 y hy hQ
  have hm := h.hY.fst_mem hy
  have hok := oracleOK_orcP ι P ⟨Ts, fun _ => []⟩ y
  have hO : ∀ i, Real N
      (orcP ι P (st.{u} (rowCode ι Ts)) (realCode.{u} y.1) (realCode.{u} y.2) i) := by
    intro i
    match i with
    | 0 => exact real_rd hTs
    | 1 => exact real_rd h.hR
    | 2 => exact real_rd hm.1
    | 3 => exact real_rd hm.2
    | 4 => exact real_rd h.hc
    | 5 => exact real_rd h.ord
    | _ + 6 => exact real_rd h.rng
  have hr := arith_real (N := N) ((arith_finalRowC h.prim.hit (ι P.i₀)).comp
    (f := fun n : ℕ => (ℓ1, n)) (Primrec.pair (Primrec.const ℓ1) Primrec.id)).toArith hO
  have he : {n | FinalRowC E.toHitData (ι P.i₀)
      (orcP ι P (st.{u} (rowCode ι Ts)) (realCode.{u} y.1) (realCode.{u} y.2)) ℓ1 n} =
      rowCode ι (P.finalT Ts ℓ1 y hQ) :=
    Set.ext fun n => (finalRowC_iff ι P h.agrees.hit Ts ℓ1 y hQ
      (O := orcP ι P (st.{u} (rowCode ι Ts)) (realCode.{u} y.1) (realCode.{u} y.2))
      (by show rd ℕ (st.{u} (rowCode ι Ts)) = _; exact rd_st _) hok.h1 hok.h2 hok.h3
      hok.h4 hok.h5 hok.h6 n).symm
  rw [← he]
  exact hr

/-- **Theorem 6 inside every transitive model.** -/
theorem tableLemmaIn (N : Set ZFSet.{u}) [TransitiveModel N] : TableLemmaIn (codingIn N) :=
  tableLemmaIn_of N (finalTIn N)

/-- The form used by `Iterand.consistentWithZFC_of_parts`. -/
theorem tableLemmaIn_ctm (N : CTM.{u}) : TableLemmaIn (codingIn N.carrier) :=
  tableLemmaIn N.carrier

end

end E1154.CTM
