import E1154.CTM.BinDigits
import E1154.CTM.ArithPure
import E1154.CTM.SepName
import E1154.CTM.Definable.RunIn
import E1154.CTM.IterandSpec

/-!
# A total name for the binary digits of a real of the generic extension (WP3b)

The input real `x` of §4 enters the run through its binary digits (`E1154.Reading`). In the final
model of the iteration this needs one name `τ` of the ground model whose value is the digit
function of `x`, and which is a total function from `ω` to `2` in every generic extension, so
that it can be used as a parameter of the forcing arguments for all generic filters at once.

* `exists_sepName_set`: separation names over any ground set (`SepName.exists_sepName` with the
  check names of the set, as `exists_sepName_omega`).
* `DigitSep`, `digitSep_pure`: the bounded formula "`z = (k, b)` with `k, b ∈ ω`, and `b = 1` if
  the arithmetical formula of `BinOneC` (core `BinDigits.lean`, through `ArithPure.arith_pure`)
  holds at `k`, `b = 0` otherwise", with `ω`, the ground parameter `arithParam` and the real code
  as parameters.
* `exists_binDigitName`: for every name `σ` of the model, one name whose value in every generic
  extension is the graph of `BinDigitC 0` at the oracle `rd ℕ (val G σ)`. It is total and
  single-valued for every oracle (`binDigitC_total`, `binDigitC_unique`), so the name is a total
  function from `ω` to `2` in every generic extension.
* `Iterand.exists_digitName`: for the full iteration and a real `x ≥ 0` of the final model, a
  name which is a total function from `ω` to `2` for every generic filter and is the digit
  function of `x` (`digitOf`) for the given one (`x ∈ M[G]` has a name `σ` with
  `val G σ = realCode x`, a cut code: `isCutCode_rd_realCode`).

Search record (26 Dec 2026): this repository: `SepName.lean` (`exists_sepName`,
`exists_sepName_omega`), `ArithPure.lean` (`arith_pure`, `arithParam_mem`), `Definable/RunIn.lean`
(`isCutCode_rd_realCode`), `TailCone.lean` (separation names with check parameters);
topology-by-example@bc1c08a `Layer007` (`PureDelta0`: `bex`, `isPair`, `isNat`, `reindex`),
`Layer009` (`genericExtension`, `val_check`, `isName_check`); no name for the digits of a real
there (its reals are subsets of `ω`, not binary expansions). Mathlib: no forcing.
-/

universe u

namespace E1154.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller ForcingToolkit.CTM
  TransitiveModel

noncomputable section

/-! ### Separation names over a ground set -/

/-- **Separation names over a ground set.** For a bounded formula `R`, fixed parameter names `ν`
and a set `X` of the model, one name evaluates to `{x ∈ X | R (x, val G ν)}` in every generic
extension. -/
theorem exists_sepName_set (M : CTM.{u}) (P : ForcingPoset M.carrier)
    {R : (ℕ → ZFSet.{u}) → Prop} (hR : PureDelta0 R) {X : ZFSet.{u}} (hX : X ∈ M.carrier)
    {ν : ℕ → ZFSet.{u}} (hν : ∀ i, ν i ∈ M.carrier) (hνn : ∀ i, IsName P.P (ν i)) :
    ∃ τ ∈ M.carrier, IsName P.P τ ∧ ∀ G, IsGeneric P G → ∀ x, x ∈ val G τ ↔
      x ∈ X ∧ R (envCons x (val G ∘ ν)) := by
  have hCn : ∀ τ ∈ dom (check P.one X), IsName P.P τ := fun τ hτ ↦ by
    obtain ⟨y, -, rfl⟩ := mem_dom_check.mp hτ
    exact isName_check P.one_mem_P y
  obtain ⟨τ, hτ, hτn, h⟩ := exists_sepName M P hR (dom_mem (check_mem P.one_mem hX)) hCn hν hνn
  refine ⟨τ, hτ, hτn, fun G hG x ↦ (h G hG x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨ρ, hρ, rfl, hR⟩
    obtain ⟨y, hy, rfl⟩ := mem_dom_check.mp hρ
    rw [val_check hG.one_mem] at hR ⊢
    exact ⟨hy, hR⟩
  · rintro ⟨hx, hR⟩
    exact ⟨check P.one x, mem_dom_check.mpr ⟨x, hx, rfl⟩, val_check hG.one_mem x, hR⟩

/-! ### The bounded formula of the digit graph -/

/-- The variables of the arithmetical formula inside the digit matrix: `ω`, the ground
parameter, the number `k` and (for every oracle index) the real code. -/
def digitSlot : ℕ → ℕ
  | 0 => 3
  | 1 => 4
  | 2 => 1
  | _ => 5

/-- The matrix, in the variables `b, k, z, ω, arithParam, code`: `z = (k, b)`, and `b` is `1` or
`0` according as `Φ` holds at `k`. -/
def DigitMatrix (Φ : (ℕ → ZFSet.{u}) → Prop) (ρ : ℕ → ZFSet.{u}) : Prop :=
  ρ 2 = ZFSet.pair (ρ 1) (ρ 0) ∧
    ((ρ 0 = zfNat 1 ∧ Φ (ρ ∘ digitSlot)) ∨ (ρ 0 = zfNat 0 ∧ ¬ Φ (ρ ∘ digitSlot)))

/-- The digit graph, in the variables `z, ω, arithParam, code`: `z = (k, b)` with `k, b ∈ ω`
and the matrix. -/
def DigitSep (Φ : (ℕ → ZFSet.{u}) → Prop) (ρ : ℕ → ZFSet.{u}) : Prop :=
  ∃ k ∈ ρ 1, ∃ b ∈ envCons k ρ 2, DigitMatrix Φ (envCons b (envCons k ρ))

theorem digitSep_pure {Φ : (ℕ → ZFSet.{u}) → Prop} (hΦ : PureDelta0 Φ) :
    PureDelta0 (DigitSep Φ) :=
  (PureDelta0.bex 1 (PureDelta0.bex 2 ((PureDelta0.isPair 1 0 2).and
    (((PureDelta0.isNat 1 0).and (hΦ.reindex digitSlot)).or
      ((PureDelta0.isNat 0 0).and (hΦ.reindex digitSlot).not))))).of_iff fun _ ↦ Iff.rfl

/-- The parameter names of the digit name: `ω`, the ground parameter and the name `σ`. -/
def digitParams (one σ : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => check one ZFSet.omega
  | 1 => check one arithParam.{u}
  | _ => σ

/-! ### The digit name -/

/-- **The digit name of a name.** For a name `σ` of the model, one name whose value in every
generic extension is the graph of `BinDigitC 0` at the oracle `rd ℕ (val G σ)`: the pairs
`(k, b)` of numerals with `b` the digit `k` of the real coded by `val G σ`. -/
theorem exists_binDigitName (M : CTM.{u}) (P : ForcingPoset M.carrier) {σ : ZFSet.{u}}
    (hσ : σ ∈ M.carrier) (hσn : IsName P.P σ) :
    ∃ τ ∈ M.carrier, IsName P.P τ ∧ ∀ G, IsGeneric P G → ∀ z, z ∈ val G τ ↔
      ∃ j b : ℕ, z = ZFSet.pair (zfNat j) (zfNat b) ∧
        BinDigitC 0 (fun _ ↦ rd ℕ (val G σ)) (j, b) := by
  obtain ⟨Φ, hΦ, hsem⟩ := arith_pure.{u} (arith_binOneC' 0)
  have hw : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have hν : ∀ i, digitParams P.one σ i ∈ M.carrier := by
    intro i
    rcases i with _ | _ | i
    · exact check_mem P.one_mem hw
    · exact check_mem P.one_mem arithParam_mem
    · exact hσ
  have hνn : ∀ i, IsName P.P (digitParams P.one σ i) := by
    intro i
    rcases i with _ | _ | i
    · exact isName_check P.one_mem_P _
    · exact isName_check P.one_mem_P _
    · exact hσn
  obtain ⟨τ, hτ, hτn, h⟩ := exists_sepName_set M P (digitSep_pure hΦ)
    (TransitiveModel.prod_mem hw hw) hν hνn
  refine ⟨τ, hτ, hτn, fun G hG z ↦ ?_⟩
  have h0 : val G (digitParams P.one σ 0) = ZFSet.omega :=
    val_check hG.one_mem ZFSet.omega
  have h1 : val G (digitParams P.one σ 1) = arithParam.{u} :=
    val_check hG.one_mem arithParam.{u}
  -- the arithmetical formula at a numeral
  have hΦk : ∀ (b k : ZFSet.{u}) (j : ℕ), k = zfNat j →
      (Φ (envCons b (envCons k (envCons z (val G ∘ digitParams P.one σ))) ∘ digitSlot) ↔
        BinOneC 0 (fun _ ↦ rd ℕ (val G σ)) j) := by
    intro b k j hk
    have e := hsem (envCons b (envCons k (envCons z (val G ∘ digitParams P.one σ))) ∘ digitSlot)
      h0 h1 j hk
    exact e.trans (binOneC_congr (by rfl) j)
  rw [h G hG z]
  constructor
  · rintro ⟨-, k, hk, b, -, he, hc⟩
    change k ∈ val G (digitParams P.one σ 0) at hk
    change z = ZFSet.pair k b at he
    rw [h0] at hk
    obtain ⟨j, rfl⟩ := mem_omega_iff.mp hk
    have hΦ' := hΦk b (zfNat j) j rfl
    rcases hc with ⟨hb1, hφ⟩ | ⟨hb0, hφ⟩
    · change b = zfNat 1 at hb1
      subst hb1
      exact ⟨j, 1, he, Or.inl ⟨rfl, hΦ'.mp hφ⟩⟩
    · change b = zfNat 0 at hb0
      subst hb0
      exact ⟨j, 0, he, Or.inr ⟨rfl, fun h' ↦ hφ (hΦ'.mpr h')⟩⟩
  · rintro ⟨j, b, rfl, hd⟩
    refine ⟨ZFSet.mem_prod.mpr ⟨_, zfNat_mem_omega j, _, zfNat_mem_omega b, rfl⟩, ?_⟩
    have hΦ' := hΦk (zfNat b) (zfNat j) j rfl
    unfold DigitSep DigitMatrix
    refine ⟨zfNat j, ?_, zfNat b, ?_, rfl, ?_⟩
    · show zfNat j ∈ val G (digitParams P.one σ 0)
      rw [h0]
      exact zfNat_mem_omega j
    · show zfNat b ∈ val G (digitParams P.one σ 0)
      rw [h0]
      exact zfNat_mem_omega b
    · rcases hd with ⟨hb, hd⟩ | ⟨hb, hd⟩
      · change b = 1 at hb
        subst hb
        exact Or.inl ⟨rfl, hΦ'.mpr hd⟩
      · change b = 0 at hb
        subst hb
        exact Or.inr ⟨rfl, fun h' ↦ hd (hΦ'.mp h')⟩

end

namespace Iterand

/-- **A total name for the digits of a real of the final model.** For a generic filter `G` of
the full iteration and a real `x ≥ 0` of `M[G]`, a name of `M` which in every generic extension
is a total function from `ω` to `2` (a set of pairs `(k, b)`, single-valued, defined on all of
`ω`), and which for `G` is the digit function of `x`: `(j, 1) ∈ val G τ` exactly when the digit
`j` of `x` is `1`. -/
theorem exists_digitName {M : CTM.{u}} {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) {x : ℝ}
    (hx : x ∈ RealsIn (M.extend _ hG).carrier) (h0 : 0 ≤ x) :
    ∃ τ ∈ M.carrier, IsName (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)).P τ ∧
      (∀ G', IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G' →
        ∀ k ∈ ZFSet.omega.{u}, ∃ b ∈ zfNat.{u} 2, ZFSet.pair k b ∈ val G' τ) ∧
      (∀ G', IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G' →
        ∀ k b b', ZFSet.pair k b ∈ val G' τ → ZFSet.pair k b' ∈ val G' τ → b = b') ∧
      (∀ k b, ZFSet.pair k b ∈ val G τ → k ∈ ZFSet.omega.{u} ∧ b ∈ zfNat.{u} 2) ∧
      ∀ j : ℕ, (ZFSet.pair (zfNat j) (zfNat 1) ∈ val G τ ↔ digitOf x j = true) := by
  obtain ⟨σ, hσ, hσn, hσx⟩ := hx
  obtain ⟨τ, hτ, hτn, h⟩ :=
    exists_binDigitName M (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) hσ hσn
  refine ⟨τ, hτ, hτn, fun G' hG' k hk ↦ ?_, fun G' hG' k b b' hb hb' ↦ ?_,
    fun k b hb ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := mem_omega_iff.mp hk
    obtain ⟨b, hb2, hb⟩ := binDigitC_total 0 (fun _ ↦ rd ℕ (val G' σ)) j
    exact ⟨zfNat b, (zfNat_mem_zfNat_iff b 2).mpr hb2, (h G' hG' _).mpr ⟨j, b, rfl, hb⟩⟩
  · obtain ⟨j, c, he, hc⟩ := (h G' hG' _).mp hb
    obtain ⟨j', c', he', hc'⟩ := (h G' hG' _).mp hb'
    obtain ⟨hk, rfl⟩ := ZFSet.pair_inj.mp he
    obtain ⟨hk', rfl⟩ := ZFSet.pair_inj.mp he'
    have hjj : j = j' := zfNat_injective (hk.symm.trans hk')
    subst hjj
    rw [binDigitC_unique hc hc']
  · obtain ⟨j, c, he, hc⟩ := (h G hG _).mp hb
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    refine ⟨zfNat_mem_omega j, (zfNat_mem_zfNat_iff c 2).mpr ?_⟩
    rcases hc with ⟨hc, -⟩ | ⟨hc, -⟩
    · change c = 1 at hc
      omega
    · change c = 0 at hc
      omega
  · have hO : IsCutCode ((fun _ ↦ rd ℕ (val G σ)) 0) x := by
      show IsCutCode (rd ℕ (val G σ)) x
      rw [hσx]
      exact isCutCode_rd_realCode x
    rw [h G hG]
    constructor
    · rintro ⟨j', c, he, hc⟩
      obtain ⟨hj, hc1⟩ := ZFSet.pair_inj.mp he
      have hj' : j = j' := zfNat_injective hj
      have hc1' : 1 = c := zfNat_injective hc1
      subst hj' hc1'
      rcases (binDigitC_iff (i := 0) (O := fun _ ↦ rd ℕ (val G σ)) hO h0 j 1).mp hc with
        ⟨-, hd⟩ | ⟨hd, -⟩
      · exact hd
      · exact absurd hd one_ne_zero
    · intro hd
      exact ⟨j, 1, rfl,
        (binDigitC_iff (i := 0) (O := fun _ ↦ rd ℕ (val G σ)) hO h0 j 1).mpr (Or.inl ⟨rfl, hd⟩)⟩

end Iterand

end E1154.CTM
