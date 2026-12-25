import Mathlib
import TopologyByExample.Forcing.FilterMiller.Calculus
import E1154.CTM.RealsArith

/-!
# Countable stability of the internal dimension (WP1)

If a set `Y` of the plane of a transitive model `N` has bounded parts `Y ∩ [-n, n]²` of internal
dimension `≤ d`, so has `Y` (`codeDim2In_le_of_bounded_parts_of_definable`). For each `n` a code
of `N` for the part is chosen **inside `N`** with topology-by-example's internal selector
(`exists_selector_of_definable`, over the subsets of `ω` in `N`). The selected sequence is a term
of `N` (`sterm_apply_seq`), so the glued code (`glue`, `DimensionCode`) is in `N`, with any
exponent above the common exponent of the parts.

The selector needs the relation "`g` is the graph of a code of exponent `b` covering
`Y ∩ [-n, n]²`" to be definable over `N` (`GoodCode`). That is the only input not proved here.

**Search record (25 Dec 2026).** topology-by-example@`bc1c08a`: `Internal.Selector`
(`exists_selector_of_definable`), `Internal.DependentChoice`, `FilterMiller.Coding.exists_seq`
(the pattern for turning the selected function into a term), all used or followed here; nothing
on Hausdorff dimension in models. Mathlib: none. `gh search code --language lean` "countable
stability" "transitive model": nothing.
-/

open Set

universe u

namespace E1154.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller ForcingToolkit.CTM

noncomputable section

/-- `g` is the graph of a plane code of exponent `b` covering the part of `Y` in `[-n, n]²`,
for `n` the number given by `i`. -/
def GoodCode (Y : Set (ℝ × ℝ)) (b : ℝ) (i g : ZFSet.{u}) : Prop :=
  ∃ e : PlaneCode, g = st.{u} (planeGraph e) ∧ HasExponent e b ∧
    Y ∩ (Icc (-(nt i : ℝ)) (nt i) ×ˢ Icc (-(nt i : ℝ)) (nt i)) ⊆ limsupSet cell2 e

variable {N : Set ZFSet.{u}} [TransitiveModel N]

/-- A function of `N` from `ω` to subsets of `ω` is a sequence of sets of numbers of `N`. -/
theorem sterm_apply_seq {F B : ZFSet.{u}} (hFN : F ∈ N) (hBN : B ∈ N)
    (hF : ZFSet.IsFunc ZFSet.omega B F) :
    STerm N (fun ρ : ℕ → ZFSet.{u} => rd ℕ (apply F (zfNat (de ℕ (ρ 0))))) := by
  have ha : STerm N (fun ρ : ℕ → ZFSet.{u} => rd ℕ (ρ 0)) := STerm.ofDef (.var 0)
  have ha' : DefinablePred N (fun ρ => en (de ℕ (ρ 2)) ∈ ρ 0) :=
    (ha.reindex (fun | 0 => 2 | _ => 0)).of_iff fun _ _ => Iff.rfl
  have he : DefinablePred N (fun ρ => de ℕ (ρ 0) = de ℕ (ρ 2)) :=
    (Term.ofDef (.var 0)).eq (.ofDef (.var 2))
  have h2 : DefinablePred N (fun ρ => ∃ x ∈ (ZFSet.omega : ZFSet.{u}), de ℕ x = de ℕ (ρ 1) ∧
      ∃ y ∈ N, ZFSet.pair x y ∈ F ∧ en (de ℕ (ρ 0)) ∈ y) := by
    zfdef [he, ha']
  refine h2.of_iff fun ρ _ => ?_
  have hz {x : ZFSet.{u}} (hx : x ∈ ZFSet.omega) : zfNat (de ℕ x) = x := zfNat_nt hx
  constructor
  · rintro ⟨x, hx, hxe, y, -, hy, h⟩
    change en _ ∈ apply F (zfNat (de ℕ (ρ 1)))
    rwa [← hxe, hz hx, apply_eq_of_mem (isFunction_of_isFunc hF) hy]
  · intro h
    refine ⟨_, zfNat_mem_omega (de ℕ (ρ 1)), nt_zfNat _, _, ?_, ?_, h⟩
    · exact TransitiveModel.trans hBN (apply_mem_codomain hF (zfNat_mem_omega _))
    · exact pair_apply_mem (isFunction_of_isFunc hF)
        ((dom_eq_of_isFunc hF).symm ▸ zfNat_mem_omega _)

/-- **Countable choice of codes inside `N`.** If every bounded part of `Y` has a code of `N` of
exponent `b`, and the relation `GoodCode Y b` is definable over `N`, then codes of the parts can
be chosen so that all their gluings are codes of `N`. -/
theorem exists_glued_codes {Y : Set (ℝ × ℝ)} {b : ℝ} (hgood : Definable2 N (GoodCode.{u} Y b))
    (htot : ∀ n : ℕ, ∃ e : PlaneCode, PlaneCodeIn N e ∧ HasExponent e b ∧
      Y ∩ (Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n) ⊆ limsupSet cell2 e) :
    ∃ e : ℕ → PlaneCode, (∀ n, HasExponent (e n) b ∧
      Y ∩ (Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n) ⊆ limsupSet cell2 (e n)) ∧
      ∀ m0, PlaneCodeIn N (glue e m0) := by
  have hω : (ZFSet.omega : ZFSet.{u}) ∈ N := TransitiveModel.omega_mem
  have hBN : TransitiveModel.powersetIn N ZFSet.omega ∈ N := TransitiveModel.powersetIn_mem hω
  obtain ⟨F, hFN, hF, hFP⟩ := exists_selector_of_definable hω hBN hgood fun i _ => by
    obtain ⟨e, he, hb, hc⟩ := htot (nt i)
    exact ⟨st.{u} (planeGraph e), (TransitiveModel.mem_powersetIn hω).mpr ⟨he, st_subset _⟩,
      e, rfl, hb, hc⟩
  have hsel : ∀ n : ℕ, ∃ e : PlaneCode, apply F (zfNat.{u} n) = st.{u} (planeGraph e) ∧
      HasExponent e b ∧ Y ∩ (Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n) ⊆ limsupSet cell2 e :=
    fun n => by
      obtain ⟨e, h1, h2, h3⟩ := hFP (zfNat n) (zfNat_mem_omega n)
      rw [nt_zfNat] at h3
      exact ⟨e, h1, h2, h3⟩
  choose e he1 he2 he3 using hsel
  refine ⟨e, fun n => ⟨he2 n, he3 n⟩, fun m0 => ?_⟩
  have hS := sterm_apply_seq hFN hBN hF
  have hseq (n : ℕ) : rd ℕ (apply F (zfNat.{u} n)) = flat2 (planeGraph (e n)) := by
    rw [he1, rd_st_flat2]
  show Real N (planeGraph (glue e m0))
  refine real_flat2_iff.mp ?_
  rw [flat2_eq (Q := fun m a b p q => m0 ≤ m ∧ ∃ n, n ≤ m ∧
      Nat.pair m (Nat.pair (Nat.pair a b) (Nat.pair p q)) ∈ rd ℕ (apply F (zfNat.{u} n)))
    (fun m a b p q => by
      rw [planeGraph_glue]
      simp only [Set.mem_setOf_eq, hseq, pair_mem_flat2])]
  exact STerm.real (by rdef [Term.natPair, hS])

/-- **Countable stability of the internal dimension**, given the definability of `GoodCode`. -/
theorem codeDim2In_le_of_bounded_parts_of_definable {Y : Set (ℝ × ℝ)} {d : ENNReal}
    (hgood : ∀ b : ℚ, 0 < b → Definable2 N (GoodCode.{u} Y b))
    (h : ∀ n : ℕ, codeDim2In N (Y ∩ (Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n)) ≤ d) :
    codeDim2In N Y ≤ d := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨q1, hq10, hq1d, hq1c⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hc
  change d < ENNReal.ofReal q1 at hq1d
  change ENNReal.ofReal q1 < c at hq1c
  obtain ⟨q2, hq20, hq21, hq2c⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hq1c
  change ENNReal.ofReal q1 < ENNReal.ofReal q2 at hq21
  change ENNReal.ofReal q2 < c at hq2c
  have hq1pos : (0 : ℝ) < q1 := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hq1d)
  have hq12 : (q1 : ℝ) < q2 := (ENNReal.ofReal_lt_ofReal_iff'.mp hq21).1
  have hq2pos : (0 : ℚ) < q2 := by exact_mod_cast hq1pos.trans hq12
  have htot : ∀ n : ℕ, ∃ e : PlaneCode, PlaneCodeIn N e ∧ HasExponent e (q1 : ℝ) ∧
      Y ∩ (Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n) ⊆ limsupSet cell2 e := fun n => by
    obtain ⟨b, -, hb, e, he, heb, hc⟩ := codeDim2_lt_iff.mp ((h n).trans_lt hq1d)
    exact ⟨e, he, hasExponent_of_le heb (ENNReal.ofReal_lt_ofReal_iff'.mp hb).1.le, hc⟩
  obtain ⟨e, he, hglue⟩ := exists_glued_codes (hgood q1 (by exact_mod_cast hq1pos)) htot
  obtain ⟨m0, hm0⟩ := exists_glue_exp hq12 fun n => (he n).1
  exact (codeDim2_le_of_code hq2pos (hglue m0) hm0
    (subset_limsupSet_glue m0 fun n => (he n).2)).trans hq2c.le


/-! ## Unions of two sets -/

theorem lineCodeIn_unionCode {c c' : LineCode} (hc : LineCodeIn N c) (hc' : LineCodeIn N c')
    (m0 : ℕ) : LineCodeIn N (unionCode c c' m0) := by
  have hT : STerm N (fun ρ : ℕ → ZFSet.{u} => {x : ℕ | ∃ m a b : ℕ,
      x = Nat.pair m (Nat.pair a b) ∧ m0 ≤ m ∧
      (Nat.pair m (Nat.pair a b) ∈ rd ℕ (ρ 0) ∨ Nat.pair m (Nat.pair a b) ∈ rd ℕ (ρ 1))}) := by
    rdef [Term.natPair]
  have h := STerm.real_of hT (env2_mem hc hc')
  simp only [env2_zero, env2_one, rd_st_flat] at h
  show Real N (lineGraph (unionCode c c' m0))
  refine real_flat_iff.mp ?_
  rw [flat_eq (Q := fun m a b => m0 ≤ m ∧ (Nat.pair m (Nat.pair a b) ∈ flat (lineGraph c) ∨
      Nat.pair m (Nat.pair a b) ∈ flat (lineGraph c')))
    (fun m a b => by
      rw [lineGraph_unionCode]
      simp only [Set.mem_setOf_eq, pair_mem_flat])]
  exact h

/-- The internal dimension of a union of two sets is the larger one. -/
theorem codeDimIn_union (S T : Set ℝ) :
    codeDimIn N (S ∪ T) = max (codeDimIn N S) (codeDimIn N T) :=
  codeDim_union (fun _ _ m0 hc hc' => lineCodeIn_unionCode hc hc' m0) S T

end

end E1154.CTM
