import Mathlib
import E1154.CTM.FinalReals

/-!
# Uniform formulas for dyadic codes, exponents and covers (WP3, S19)

Built with `FinalSyntax` and `FinalReals`. For a set `g` and codes of reals:
* `lineT`: `g = st (lineGraph c)` for a line code `c` (`lineT_iff`); `planeT` for plane codes;
* `exp1T`, `exp2T`: the code has exponent `p / q` (`HasExponent`), through counting
  (`countF`) and `card ^ q ≤ 2 ^ (p n)`;
* `cover1T`: the real coded by `x` lies in `limsupSet cell1 c`; `cover2T` for points of the plane;
* `wit1T`: some code of the model with exponent `p / q` covers the set of reals coded by `r`
  (`wit1T_iff`), the condition in `codeDim`.

## Search record (25 Dec 2026)

Our own modules only (`E1154.Codes`, WP1's `E1154.CTM.Reals`). No uniform formulas for
Hausdorff-dimension codes exist in topology-by-example@`bc1c08a` or Mathlib;
`gh search code --language lean` for "HasExponent formula", "limsup cover dyadic ZFSet": no match.
-/

set_option linter.unusedSimpArgs false

universe u

namespace ForcingToolkit.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller UF ATm E1154.CTM E1154

/-! ## Exponents as inequalities of naturals -/

theorem le_two_rpow_iff (k p q n : ℕ) (hq : 1 ≤ q) :
    (k : ℝ) ≤ (2 : ℝ) ^ ((((p : ℚ) / q : ℚ) : ℝ) * n) ↔ k ^ q ≤ 2 ^ (p * n) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((((p : ℚ) / q : ℚ) : ℝ) * n) := by positivity
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg k) h2 (by omega : q ≠ 0), ← Real.rpow_natCast
    ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  have e : (((p : ℚ) / q : ℚ) : ℝ) * n * q = ((p * n : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [e, Real.rpow_natCast]
  exact_mod_cast Iff.rfl

theorem hasExponent_iff {κ : Type*} (c : ℕ → Finset κ) (p q : ℕ) (hq : 1 ≤ q) :
    HasExponent c (((p : ℚ) / q : ℚ) : ℝ) ↔ ∀ n, 1 ≤ n → (c n).card ^ q ≤ 2 ^ (p * n) := by
  unfold HasExponent
  exact forall₂_congr fun n _ => le_two_rpow_iff _ p q n hq

/-! ## Counting the members of a bounded finite set of integers -/

theorem card_eq_cnt (s : Finset ℤ) (B : ℕ) (hB : ∀ j ∈ s, -(B : ℤ) < j ∧ j < B) :
    s.card = cnt (fun i => ((i : ℤ) - B) ∈ s) (2 * B) := by
  unfold cnt
  symm
  refine Finset.card_nbij' (fun i => (i : ℤ) - B) (fun j => (j + B).toNat) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
    exact hi.2
  · intro j hj
    have := hB j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨by omega, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    simpa using hj
  · intro i _
    simp
  · intro j hj
    have := hB j hj
    simp only
    rw [Int.toNat_of_nonneg (by omega)]
    ring

/-! ## Counting through `natOf` -/

/-- `cnt` with the classical instance inside the definition, so that `simp` may rewrite the
predicate. -/
noncomputable def cntC (Q : ℕ → Prop) (n : ℕ) : ℕ := @cnt Q (Classical.decPred Q) n

theorem cntC_eq (Q : ℕ → Prop) [DecidablePred Q] (n : ℕ) : cntC Q n = cnt Q n := by
  unfold cntC cnt
  congr 2

theorem countF_tm_iff {T : Set ZFSet.{u}} [TransitiveModel T] (w n K g N m : ℕ)
    (ρ : ℕ → ZFSet.{u}) (hw : ρ w = ZFSet.omega) (hn : ρ n ∈ ZFSet.omega)
    (hK : ρ K ∈ ZFSet.omega) (hN : ρ N ∈ ZFSet.omega) :
    (countF (tmT.at_ [w + 1, n + 1, 0, K + 1, g + 1]) w N m).eval T ρ ↔
      ρ m = zfNat (cntC (fun i => en (natOf (ρ n), i, natOf (ρ K)) ∈ ρ g) (natOf (ρ N))) := by
  classical
  rw [cntC_eq]
  refine countF_iff _ _ w N m ρ (n := natOf (ρ N)) (fun i => ?_) hw (zfNat_natOf hN).symm
  rw [UF.eval_at, tmT_iff' _ (by simpa using hw) (by simpa using hn) (by simp [zfNat_mem_omega])
    (by simpa using hK)]
  simp only [List.getD_cons_zero, List.getD_cons_succ, envCons_succ, envCons_zero, natOf_zfNat]

/-! ## Comparisons of numerals, read through `natOf` -/

section NatOf

variable {T : Set ZFSet.{u}} [TransitiveModel T]

/-- All the listed entries of an assignment are numerals. -/
def AllNat (ρ : ℕ → ZFSet.{u}) : List ℕ → Prop
  | [] => True
  | i :: l => ρ i ∈ ZFSet.omega ∧ AllNat ρ l

@[simp] theorem allNat_nil (ρ : ℕ → ZFSet.{u}) : AllNat ρ [] := trivial
@[simp] theorem allNat_cons (ρ : ℕ → ZFSet.{u}) (i : ℕ) (l : List ℕ) :
    AllNat ρ (i :: l) ↔ ρ i ∈ ZFSet.omega ∧ AllNat ρ l := Iff.rfl

theorem allNat_iff {ρ : ℕ → ZFSet.{u}} {l : List ℕ} :
    AllNat ρ l ↔ ∀ i ∈ l, ρ i ∈ ZFSet.omega := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]

theorem hv_natOf {l : List ℕ} {ρ : ℕ → ZFSet.{u}} (h : AllNat ρ l) :
    ∀ i ∈ l, ρ i = zfNat (natOf (ρ i)) := fun i hi => (zfNat_natOf (allNat_iff.mp h i hi)).symm

theorem ltF_iff' (a b : ATm) (w : ℕ) (ρ : ℕ → ZFSet.{u}) (hw : ρ w = ZFSet.omega)
    (hv : AllNat ρ (a.vs ++ b.vs)) :
    (ltF a b w).eval T ρ ↔ a.ev (fun i => natOf (ρ i)) < b.ev (fun i => natOf (ρ i)) :=
  ltF_iff a b w ρ _ hw (hv_natOf hv)

theorem eqF_iff' (a b : ATm) (w : ℕ) (ρ : ℕ → ZFSet.{u}) (hw : ρ w = ZFSet.omega)
    (hv : AllNat ρ (a.vs ++ b.vs)) :
    (eqF a b w).eval T ρ ↔ a.ev (fun i => natOf (ρ i)) = b.ev (fun i => natOf (ρ i)) :=
  eqF_iff a b w ρ _ hw (hv_natOf hv)

theorem leF_iff' (a b : ATm) (w : ℕ) (ρ : ℕ → ZFSet.{u}) (hw : ρ w = ZFSet.omega)
    (hv : AllNat ρ (a.vs ++ b.vs)) :
    (leF a b w).eval T ρ ↔ a.ev (fun i => natOf (ρ i)) ≤ b.ev (fun i => natOf (ρ i)) :=
  leF_iff a b w ρ _ hw (hv_natOf hv)

end NatOf

theorem DTm.ev_mk (ν : ℕ → ℕ) (a b c : ATm) : DTm.ev ν (a, b, c) = (a.ev ν, b.ev ν, c.ev ν) :=
  rfl

/-- Unfold formulas over numerals and triples, with the semantic lemmas of the atoms. -/
syntax "ud_simp" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| ud_simp $[$loc]?) => `(tactic| simp (disch := (refine id ?_; simp [*,
      zfNat_mem_omega, allNat_cons, List.getD_cons_zero, List.getD_cons_succ, DTm.vs, ATm.vs, tv,
      dyAddD, dyMulD, dyNegD, oneD, p2, two])) only [UF.eval_mem,
      UF.eval_eq, UF.eval_not, UF.eval_and, UF.eval_or, UF.eval_imp, UF.eval_iff, UF.eval_at,
      UF.eval_bex, UF.eval_ball, UF.eval_ex, UF.eval_all,
      List.getD_cons_zero, List.getD_cons_succ, envCons_zero, envCons_succ, env3_zero, env3_one,
      env3_two, env3_add_three, ex3_iff, all3_iff, exN_iff, allN_iff, tmT_iff', dyLtD_iff,
      dyLeD_iff, ltF_iff', eqF_iff', leF_iff', ATm.ev, p2, two, natOf_zfNat, tv_ev, dyAddD_ev,
      dyMulD_ev, dyNegD_ev, oneD_ev, Prod.mk.eta, zfNat_mem_omega, Nat.reduceAdd, Nat.zero_add,
      DTm.ev_mk, countF_tm_iff] $[$loc]?)

/-! ## Line codes -/

/-- `g = st (lineGraph c)` for a line code `c`; variables `w g`. Members are triples
`(n, a, b)` standing for `a - b ∈ c n`: `g ⊆ ω`, membership depends on `n` and `a - b` only, and
the differences at each level are bounded. -/
def lineT : UF :=
  and (ball 1 (mem 0 1)) (and
    (all3 0 (all3 3 (imp (tmT.at_ [6, 5, 4, 3, 7]) (imp (eqF (.var 5) (.var 2) 6)
      (imp (eqF (.add (.var 4) (.var 0)) (.add (.var 1) (.var 3)) 6) (tmT.at_ [6, 2, 1, 0, 7]))))))
    (allN 0 (exN 1 (all3 2 (imp (tmT.at_ [5, 2, 1, 0, 6]) (imp (eqF (.var 2) (.var 4) 5)
      (and (ltF (.var 1) (.add (.var 0) (.var 3)) 5) (ltF (.var 0) (.add (.var 1) (.var 3)) 5))))))))

theorem mem_lineGraph {c : LineCode} {t : ℕ × ℕ × ℕ} :
    t ∈ lineGraph c ↔ ((t.2.1 : ℤ) - t.2.2) ∈ c t.1 := Iff.rfl

/-- The sets of triples that are graphs of line codes. -/
theorem exists_lineGraph_iff (C : Set (ℕ × ℕ × ℕ)) :
    (∃ c : LineCode, C = lineGraph c) ↔
      (∀ t t' : ℕ × ℕ × ℕ, t ∈ C → t.1 = t'.1 → t.2.1 + t'.2.2 = t'.2.1 + t.2.2 → t' ∈ C) ∧
      (∀ n, ∃ B : ℕ, ∀ t : ℕ × ℕ × ℕ, t ∈ C → t.1 = n → t.2.1 < t.2.2 + B ∧ t.2.2 < t.2.1 + B) := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun t t' ht h1 h2 => ?_, fun n => ?_⟩
    · rw [mem_lineGraph] at ht ⊢
      rw [← h1]
      convert ht using 1
      omega
    · refine ⟨(c n).sup Int.natAbs + 1, fun t ht h1 => ?_⟩
      rw [mem_lineGraph, h1] at ht
      have := Finset.le_sup (f := Int.natAbs) ht
      omega
  · rintro ⟨hsat, hbd⟩
    choose B hB using hbd
    classical
    let c : LineCode := fun n =>
      (Finset.Ioo (-(B n : ℤ)) (B n)).filter fun j => (n, j.toNat, (-j).toNat) ∈ C
    refine ⟨c, Set.ext fun t => ?_⟩
    rw [mem_lineGraph]
    simp only [c, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · intro ht
      have hb := hB t.1 t ht rfl
      exact ⟨⟨by omega, by omega⟩, hsat t _ ht rfl (by simp only; omega)⟩
    · rintro ⟨-, ht⟩
      exact hsat _ t ht rfl (by simp only; omega)

theorem lineT_iff {T : Set ZFSet.{u}} [TransitiveModel T] (ρ : ℕ → ZFSet.{u})
    (hw : ρ 0 = ZFSet.omega) : lineT.eval T ρ ↔ ∃ c : LineCode, ρ 1 = st (lineGraph c) := by
  simp only [lineT]
  ud_simp
  rw [hw]
  constructor
  · rintro ⟨hsub, hsat, hbd⟩
    obtain ⟨c, hc⟩ := (exists_lineGraph_iff (rd (ℕ × ℕ × ℕ) (ρ 1))).mpr
      ⟨fun t t' ht h1 h2 => hsat t t' ht h1 h2,
        fun n => let ⟨B, hB⟩ := hbd n; ⟨B, fun t ht h1 => hB t ht h1⟩⟩
    exact ⟨c, by rw [← hc, st_rd_of_subset fun x hx => hsub x hx]⟩
  · rintro ⟨c, hc⟩
    rw [hc]
    obtain ⟨hsat, hbd⟩ := (exists_lineGraph_iff (lineGraph c)).mp ⟨c, rfl⟩
    refine ⟨fun x hx => st_subset _ hx, fun t t' ht h1 h2 => ?_, fun n => ?_⟩
    · rw [en_mem_st] at ht ⊢
      exact hsat t t' ht h1 h2
    · obtain ⟨B, hB⟩ := hbd n
      exact ⟨B, fun t ht h1 => hB t (en_mem_st.mp ht) h1⟩

/-! ## Exponents of line codes -/

/-- Counting a window of integers. -/
theorem cnt_sub_mem (s : Finset ℤ) (K L : ℕ) :
    cnt (fun i => ((i : ℤ) - K) ∈ s) L = (s.filter fun j => -(K : ℤ) ≤ j ∧ j < L - K).card := by
  unfold cnt
  refine Finset.card_nbij' (fun i => (i : ℤ) - K) (fun j => (j + K).toNat) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi ⊢
    exact ⟨hi.2, by omega, by omega⟩
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj ⊢
    refine ⟨by omega, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    simpa using hj.1
  · intro i _
    simp
  · intro j hj
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
    simp only
    rw [Int.toNat_of_nonneg (by omega)]
    ring

/-- A bound on the counts of all windows is a bound on the cardinality. -/
theorem forall_window_iff (s : Finset ℤ) (q X : ℕ) :
    (∀ K L : ℕ, (s.filter fun j => -(K : ℤ) ≤ j ∧ j < L - K).card ^ q ≤ X) ↔ s.card ^ q ≤ X := by
  constructor
  · intro h
    have hK := h (s.sup Int.natAbs + 1) (2 * (s.sup Int.natAbs + 1))
    rwa [Finset.filter_true_of_mem] at hK
    intro j hj
    have := Finset.le_sup (f := Int.natAbs) hj
    constructor <;> push_cast <;> omega
  · intro h K L
    exact (Nat.pow_le_pow_left (Finset.card_filter_le _ _) q).trans h

theorem en_mem_lineGraph (c : LineCode) (t : ℕ × ℕ × ℕ) :
    en.{u} t ∈ st.{u} (lineGraph c) ↔ ((t.2.1 : ℤ) - t.2.2) ∈ c t.1 := by
  rw [en_mem_st, mem_lineGraph]

/-- The line code coded by `g` has exponent `p / q`; variables `w g p q`. For every level
`n ≥ 1` and window `[-K, L - K)`, the number `m` of members of the level in the window has
`m ^ q ≤ 2 ^ (p n)`. -/
def expT : UF :=
  allN 0 (imp (leF (.succ .zero) (.var 0) 1) (allN 1 (allN 2 (allN 3
    (imp (countF (tmT.at_ [5, 4, 0, 3, 6]) 4 1 0)
      (leF (.pow (.var 0) (.var 7)) (.pow two (.mul (.var 6) (.var 3))) 4))))))

theorem cnt_lineGraph (c : LineCode) (n K L : ℕ) :
    cntC (fun i => en.{u} (n, i, K) ∈ st.{u} (lineGraph c)) L =
      ((c n).filter fun j => -(K : ℤ) ≤ j ∧ j < L - K).card := by
  rw [← cnt_sub_mem, ← cntC_eq]
  simp only [en_mem_lineGraph]

theorem expT_iff {T : Set ZFSet.{u}} [TransitiveModel T] (ρ : ℕ → ZFSet.{u})
    (hw : ρ 0 = ZFSet.omega) {c : LineCode} (hg : ρ 1 = st (lineGraph c)) {p q : ℕ}
    (hp : ρ 2 = zfNat p) (hq : ρ 3 = zfNat q) (hq1 : 1 ≤ q) :
    expT.eval T ρ ↔ HasExponent c (((p : ℚ) / q : ℚ) : ℝ) := by
  have hp' : ρ 2 ∈ ZFSet.omega := hp ▸ zfNat_mem_omega p
  have hq' : ρ 3 ∈ ZFSet.omega := hq ▸ zfNat_mem_omega q
  simp only [expT]
  ud_simp
  simp only [hp, hq, hg, natOf_zfNat, zfNat_injective.eq_iff, cnt_lineGraph]
  rw [hasExponent_iff c p q hq1]
  refine forall₂_congr fun n _ => ?_
  rw [← forall_window_iff (c n) q (2 ^ (p * n))]
  exact forall₂_congr fun K L => ⟨fun h => h _ rfl, fun h m hm => hm ▸ h⟩

/-! ## Covers by line codes -/

theorem dy_le_iff_forall (t : ℕ × ℕ × ℕ) (y : ℝ) : dy t ≤ y ↔ ∀ s, dy s < dy t → dy s < y := by
  constructor
  · exact fun h s hs => hs.trans_le h
  · intro h
    by_contra hlt
    obtain ⟨s, h1, h2⟩ := exists_dy_btwn (not_le.mp hlt)
    exact (h s h2).not_gt h1

theorem le_dy_iff_forall (t : ℕ × ℕ × ℕ) (y : ℝ) : y ≤ dy t ↔ ∀ s, dy s < y → dy s < dy t := by
  constructor
  · exact fun h s hs => hs.trans_le h
  · intro h
    by_contra hlt
    obtain ⟨s, h1, h2⟩ := exists_dy_btwn (not_le.mp hlt)
    exact (h s h2).not_gt h1

theorem dy_int (a b n : ℕ) : dy (a, b, n) = (((a : ℤ) - b : ℤ) : ℝ) / 2 ^ n := by
  simp [dy]

theorem dy_int_succ (a b n : ℕ) : dy (a + 1, b, n) = ((((a : ℤ) - b : ℤ) : ℝ) + 1) / 2 ^ n := by
  simp [dy]
  ring

/-- A point lies in the limsup set of a line code, read on triples. -/
theorem mem_limsupSet_iff (c : LineCode) (y : ℝ) :
    y ∈ limsupSet cell1 c ↔ ∀ N : ℕ, ∃ n, N ≤ n ∧ ∃ a b : ℕ, ((a : ℤ) - b) ∈ c n ∧
      dy (a, b, n) ≤ y ∧ y ≤ dy (a + 1, b, n) := by
  unfold limsupSet cell1
  refine forall_congr' fun N => exists_congr fun n => and_congr Iff.rfl ?_
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    refine ⟨j.toNat, (-j).toNat, ?_, ?_, ?_⟩
    · convert hj using 1
      omega
    · rw [dy_int]
      convert h1 using 3
      omega
    · rw [dy_int_succ]
      convert h2 using 4
      omega
  · rintro ⟨a, b, hj, h1, h2⟩
    exact ⟨_, hj, (dy_int a b n) ▸ h1, (dy_int_succ a b n) ▸ h2⟩

/-- The reals coded by `r` lie in the limsup set of the line code coded by `g`;
variables `w g r`. -/
def coverT : UF :=
  ball 2 (allN 1 (exN 2 (and (leF (.var 1) (.var 0) 3) (exN 3 (exN 4
    (and (tmT.at_ [5, 2, 1, 0, 6]) (and
      (all3 5 (imp (dyLtD (tv 0) (.var 4, .var 3, .var 5) 8) (tmT.at_ [8, 2, 1, 0, 7])))
      (all3 5 (imp (tmT.at_ [8, 2, 1, 0, 7]) (dyLtD (tv 0) (.succ (.var 4), .var 3, .var 5) 8))))))))))

theorem coverT_iff {T : Set ZFSet.{u}} [TransitiveModel T] (ρ : ℕ → ZFSet.{u})
    (hw : ρ 0 = ZFSet.omega) {c : LineCode} (hg : ρ 1 = st (lineGraph c)) {S : Set ℝ}
    (hr : ρ 2 = E1154.CTM.codeSet S) : coverT.eval T ρ ↔ S ⊆ limsupSet cell1 c := by
  simp only [coverT]
  ud_simp
  rw [hr, hg]
  simp only [en_mem_lineGraph]
  constructor
  · intro h y hy
    rw [mem_limsupSet_iff]
    intro N
    obtain ⟨n, hn, a, b, hab, h1, h2⟩ := h (realCode y) (realCode_mem_codeSet.mpr hy) N
    simp only [en_mem_realCode] at h1 h2
    exact ⟨n, hn, a, b, hab, (dy_le_iff_forall _ _).mpr h1, (le_dy_iff_forall _ _).mpr h2⟩
  · intro h x hx N
    obtain ⟨y, hy, rfl⟩ := mem_codeSet.mp hx
    obtain ⟨n, hn, a, b, hab, h1, h2⟩ := (mem_limsupSet_iff c y).mp (h hy) N
    simp only [en_mem_realCode]
    exact ⟨n, hn, a, b, hab, (dy_le_iff_forall _ _).mp h1, (le_dy_iff_forall _ _).mp h2⟩

/-! ## Witnesses for the code dimension -/

/-- Some line code of the model, with exponent `p / q`, covers the reals coded by `r`;
variables `w r p q`. -/
def witT : UF :=
  ex (and (lineT.at_ [1, 0]) (and (expT.at_ [1, 0, 3, 4]) (coverT.at_ [1, 0, 2])))

/-- The condition in `codeDim`: an available code of exponent `b` covers `S`. -/
def Wit (avail : LineCode → Prop) (S : Set ℝ) (b : ℝ) : Prop :=
  ∃ c, avail c ∧ HasExponent c b ∧ S ⊆ limsupSet cell1 c

theorem witT_iff {T : Set ZFSet.{u}} [TransitiveModel T] (ρ : ℕ → ZFSet.{u})
    (hw : ρ 0 = ZFSet.omega) {S : Set ℝ} (hr : ρ 1 = E1154.CTM.codeSet S) {p q : ℕ}
    (hp : ρ 2 = zfNat p) (hq : ρ 3 = zfNat q) (hq1 : 1 ≤ q) :
    witT.eval T ρ ↔ Wit (LineCodeIn T) S (((p : ℚ) / q : ℚ) : ℝ) := by
  simp only [witT, UF.eval_ex, UF.eval_and, UF.eval_at]
  constructor
  · rintro ⟨g, hgT, hl, he, hc⟩
    rw [lineT_iff _ (by simpa using hw)] at hl
    obtain ⟨c, hgc⟩ := hl
    simp only [List.getD_cons_zero, List.getD_cons_succ, envCons_zero, envCons_succ] at hgc
    rw [expT_iff _ (by simpa using hw) (by simpa using hgc) (by simpa using hp)
      (by simpa using hq) hq1] at he
    rw [coverT_iff _ (by simpa using hw) (by simpa using hgc) (by simpa using hr)] at hc
    exact ⟨c, show st (lineGraph c) ∈ T from hgc ▸ hgT, he, hc⟩
  · rintro ⟨c, hcT, he, hc⟩
    refine ⟨st (lineGraph c), hcT, ?_, ?_, ?_⟩
    · rw [lineT_iff _ (by simpa using hw)]
      exact ⟨c, by simp⟩
    · rwa [expT_iff _ (by simpa using hw) (c := c) (by simp) (by simpa using hp)
        (by simpa using hq) hq1]
    · rwa [coverT_iff _ (by simpa using hw) (c := c) (by simp) (by simpa using hr)]

theorem hasExponent_mono {κ : Type*} {c : ℕ → Finset κ} {b b' : ℝ} (h : HasExponent c b)
    (hb : b ≤ b') : HasExponent c b' := fun n hn =>
  (h n hn).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n)))

theorem Wit.mono {avail : LineCode → Prop} {S : Set ℝ} {b b' : ℝ} (h : Wit avail S b)
    (hb : b ≤ b') : Wit avail S b' :=
  let ⟨c, hc, he, hS⟩ := h
  ⟨c, hc, hasExponent_mono he hb, hS⟩

theorem codeDim_eq_zero_iff (avail : LineCode → Prop) (S : Set ℝ) :
    codeDim avail S = 0 ↔ ∀ b : ℚ, 0 < b → Wit avail S b := by
  constructor
  · intro h b hb
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have : codeDim avail S < ENNReal.ofReal b := h ▸ ENNReal.ofReal_pos.mpr hb'
    obtain ⟨b', -, hlt, c, hc, he, hS⟩ := codeDim_lt_iff.mp this
    exact Wit.mono ⟨c, hc, he, hS⟩ ((ENNReal.ofReal_lt_ofReal_iff hb').mp hlt).le
  · intro h
    by_contra hne
    obtain ⟨q, -, hq0, hq⟩ := ENNReal.lt_iff_exists_rat_btwn.mp (pos_iff_ne_zero.mpr hne)
    have hq0' : (0 : ℚ) < q := by
      have := ENNReal.ofReal_pos.mp hq0
      exact_mod_cast this
    obtain ⟨c, hc, he, hS⟩ := h q hq0'
    exact (codeDim_le_of_code hq0' hc he hS).not_gt hq

theorem codeDim_eq_one_iff (avail : LineCode → Prop) (S : Set ℝ) :
    codeDim avail S = 1 ↔
      (∀ b : ℚ, 0 < b → b < 1 → ¬ Wit avail S b) ∧ (∀ b : ℚ, 1 < b → Wit avail S b) := by
  constructor
  · intro h
    refine ⟨fun b hb hb1 ⟨c, hc, he, hS⟩ => ?_, fun b hb => ?_⟩
    · have := codeDim_le_of_code hb hc he hS
      rw [h] at this
      have h1 : ENNReal.ofReal (b : ℝ) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by exact_mod_cast hb1)
      exact this.not_gt h1
    · have hb' : (1 : ℝ) < b := by exact_mod_cast hb
      have hlt : codeDim avail S < ENNReal.ofReal b := by
        rw [h, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (one_pos.trans hb')).mpr hb'
      obtain ⟨b', -, hlt', c, hc, he, hS⟩ := codeDim_lt_iff.mp hlt
      exact Wit.mono ⟨c, hc, he, hS⟩
        ((ENNReal.ofReal_lt_ofReal_iff (one_pos.trans hb')).mp hlt').le
  · rintro ⟨h0, h1⟩
    refine le_antisymm ?_ ?_
    · by_contra hlt
      obtain ⟨q, -, hq1, hq⟩ := ENNReal.lt_iff_exists_rat_btwn.mp (not_le.mp hlt)
      have hq1' : (1 : ℚ) < q := by
        rw [← ENNReal.ofReal_one] at hq1
        have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mp hq1
        exact_mod_cast this
      obtain ⟨c, hc, he, hS⟩ := h1 q hq1'
      exact (codeDim_le_of_code (one_pos.trans hq1') hc he hS).not_gt hq
    · by_contra hlt
      obtain ⟨b, hb, hb1, c, hc, he, hS⟩ := codeDim_lt_iff.mp (not_le.mp hlt)
      have hb1' : b < 1 := by
        rw [← ENNReal.ofReal_one] at hb1
        have := (ENNReal.ofReal_lt_ofReal_iff one_pos).mp hb1
        exact_mod_cast this
      exact h0 b hb hb1' ⟨c, hc, he, hS⟩

/-- Positive rationals as quotients of positive naturals. -/
theorem forall_pos_rat_iff (P : ℚ → Prop) :
    (∀ b : ℚ, 0 < b → P b) ↔ ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → P ((p : ℚ) / q) := by
  constructor
  · intro h p q hp hq
    exact h _ (div_pos (by exact_mod_cast hp) (by exact_mod_cast hq))
  · intro h b hb
    have hn : 0 < b.num := Rat.num_pos.mpr hb
    have e : ((b.num.toNat : ℕ) : ℚ) / (b.den : ℕ) = b := by
      rw [show ((b.num.toNat : ℕ) : ℚ) = (b.num : ℚ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le]]
      exact Rat.num_div_den b
    rw [← e]
    exact h _ _ (by omega) b.den_pos

/-! ## Dimension `0` and dimension `1` -/

/-- `codeDim = 0` for the reals coded by `r`; variables `w r`. Every exponent `p / q > 0` has a
witness. -/
def dim0T : UF :=
  allN 0 (allN 1 (imp (leF (.succ .zero) (.var 1) 2) (imp (leF (.succ .zero) (.var 0) 2)
    (witT.at_ [2, 3, 1, 0]))))

/-- `codeDim = 1` for the reals coded by `r`; variables `w r`. No exponent `p / q < 1` has a
witness, and every exponent `p / q > 1` has one. -/
def dim1T : UF :=
  and (allN 0 (allN 1 (imp (leF (.succ .zero) (.var 1) 2) (imp (ltF (.var 1) (.var 0) 2)
      (not (witT.at_ [2, 3, 1, 0]))))))
    (allN 0 (allN 1 (imp (leF (.succ .zero) (.var 0) 2) (imp (ltF (.var 0) (.var 1) 2)
      (witT.at_ [2, 3, 1, 0])))))

theorem witT_at_iff {T : Set ZFSet.{u}} [TransitiveModel T] (ρ : ℕ → ZFSet.{u})
    (hw : ρ 0 = ZFSet.omega) {S : Set ℝ} (hr : ρ 1 = E1154.CTM.codeSet S) (p q : ℕ) (hq1 : 1 ≤ q) :
    (witT.at_ [2, 3, 1, 0]).eval T (envCons (zfNat q) (envCons (zfNat p) ρ)) ↔
      Wit (LineCodeIn T) S (((p : ℚ) / q : ℚ) : ℝ) := by
  rw [UF.eval_at]
  exact witT_iff _ (by simpa using hw) (by simpa using hr) (by simp) (by simp) hq1

theorem dim0T_iff {T : Set ZFSet.{u}} [TransitiveModel T] (ρ : ℕ → ZFSet.{u})
    (hw : ρ 0 = ZFSet.omega) {S : Set ℝ} (hr : ρ 1 = E1154.CTM.codeSet S) :
    dim0T.eval T ρ ↔ codeDimIn T S = 0 := by
  rw [codeDimIn, codeDim_eq_zero_iff, forall_pos_rat_iff]
  simp only [dim0T, UF.eval_imp]
  rw [allN_iff _ _ _ hw]
  refine forall_congr' fun p => ?_
  rw [allN_iff _ _ _ (by simpa using hw)]
  refine forall_congr' fun q => ?_
  simp only [UF.eval_imp, UF.eval_not]
  rw [leF_iff' _ _ _ _ (by simpa using hw) (by simp [ATm.vs, zfNat_mem_omega]),
    leF_iff' _ _ _ _ (by simpa using hw) (by simp [ATm.vs, zfNat_mem_omega])]
  simp only [ATm.ev, envCons_zero, envCons_succ, natOf_zfNat, Nat.zero_add]
  refine imp_congr_right fun _ => ?_
  exact forall_congr' fun hq => witT_at_iff ρ hw hr p q hq

theorem dim1T_iff {T : Set ZFSet.{u}} [TransitiveModel T] (ρ : ℕ → ZFSet.{u})
    (hw : ρ 0 = ZFSet.omega) {S : Set ℝ} (hr : ρ 1 = E1154.CTM.codeSet S) :
    dim1T.eval T ρ ↔ codeDimIn T S = 1 := by
  rw [codeDimIn, codeDim_eq_one_iff]
  have h1 : (∀ b : ℚ, 1 < b → Wit (LineCodeIn T) S b) ↔
      ∀ b : ℚ, 0 < b → 1 < b → Wit (LineCodeIn T) S b :=
    ⟨fun h b _ hb => h b hb, fun h b hb => h b (one_pos.trans hb) hb⟩
  rw [h1, forall_pos_rat_iff (fun b => b < 1 → ¬ Wit (LineCodeIn T) S b),
    forall_pos_rat_iff (fun b => 1 < b → Wit (LineCodeIn T) S b)]
  simp only [dim1T, UF.eval_imp, UF.eval_and, UF.eval_not]
  rw [allN_iff _ _ _ hw, allN_iff _ _ _ hw]
  refine and_congr (forall_congr' fun p => ?_) (forall_congr' fun p => ?_)
  · rw [allN_iff _ _ _ (by simpa using hw)]
    refine forall_congr' fun q => ?_
    simp only [UF.eval_imp, UF.eval_not]
    rw [leF_iff' _ _ _ _ (by simpa using hw) (by simp [ATm.vs, zfNat_mem_omega]),
      ltF_iff' _ _ _ _ (by simpa using hw) (by simp [ATm.vs, zfNat_mem_omega])]
    simp only [ATm.ev, envCons_zero, envCons_succ, natOf_zfNat, Nat.zero_add]
    constructor
    · intro h hp hq hpq
      have hpq' : p < q := by
        rw [div_lt_one (by exact_mod_cast hq)] at hpq
        exact_mod_cast hpq
      rw [← witT_at_iff ρ hw hr p q hq]
      exact h hp hpq'
    · intro h hp hpq
      have hq : 1 ≤ q := by omega
      rw [witT_at_iff ρ hw hr p q hq]
      refine h hp hq ?_
      rw [div_lt_one (by exact_mod_cast hq)]
      exact_mod_cast hpq
  · rw [allN_iff _ _ _ (by simpa using hw)]
    refine forall_congr' fun q => ?_
    simp only [UF.eval_imp, UF.eval_not]
    rw [leF_iff' _ _ _ _ (by simpa using hw) (by simp [ATm.vs, zfNat_mem_omega]),
      ltF_iff' _ _ _ _ (by simpa using hw) (by simp [ATm.vs, zfNat_mem_omega])]
    simp only [ATm.ev, envCons_zero, envCons_succ, natOf_zfNat, Nat.zero_add]
    constructor
    · intro h hp hq hpq
      have hpq' : q < p := by
        rw [one_lt_div (by exact_mod_cast hq)] at hpq
        exact_mod_cast hpq
      rw [← witT_at_iff ρ hw hr p q hq]
      exact h hq hpq'
    · intro h hq hpq
      rw [witT_at_iff ρ hw hr p q hq]
      refine h (by omega) hq ?_
      rw [one_lt_div (by exact_mod_cast hq)]
      exact_mod_cast hpq

end ForcingToolkit.CTM
