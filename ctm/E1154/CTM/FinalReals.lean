import Mathlib
import E1154.CTM.FinalSyntax
import E1154.CTM.Reals

/-!
# Uniform formulas for cut codes of reals and their ring operations (WP3, S19; generic)

Built with `FinalSyntax`. A real is coded by its cut, a subset of `ω` (`E1154.CTM.realCode`,
`ForcingToolkit.CTM.cut`). Triples of naturals are numbered by `Nat.pair`, so quantifiers over
triples are three bounded quantifiers over `ω` (`ex3`, `all3`). Membership of a triple in a code
is `tmT`, and comparison of dyadic triples is `dyLtD` (`dy_lt_iff`).

* `realT`: "`z` is the code of a real" (`realT_iff`), through the characterisation of cuts as
  nonempty, proper, downward closed, open sets of triples (`isCutSet_iff`).
* `sumT`, `negT`, `mulT'`, `oneT'`: "`z` codes `x + y`", "`-x`", "`x * y`", "`1`", through
  `cut_add`, `cut_neg`, `cut_mul` of `RealsCut`.
* `ringT`: "`r` is the set of codes of a subring of `ℝ`" (`ringT_iff`).

## Search record (25 Dec 2026)

Nothing to reuse beyond our own modules. WP1's `RealsCut` and `Reals` give the codes and the
first-order form of the operations. topology-by-example@`bc1c08a` has no uniform formulas for
reals (its `FilterMiller.Real` is membership of a set of naturals in one model).
`gh search code --language lean` for "Dedekind cut formula ZFSet", "real code subring formula":
no match.
-/

set_option linter.unusedSimpArgs false

universe u

namespace ForcingToolkit.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller UF ATm E1154.CTM

/-! ## Quantifiers over numerals and triples -/

/-- Three numerals in front of an assignment: `c` at `0`, `b` at `1`, `a` at `2`. -/
def env3 (t : ℕ × ℕ × ℕ) (ρ : ℕ → ZFSet.{u}) : ℕ → ZFSet.{u} :=
  envCons (zfNat t.2.2) (envCons (zfNat t.2.1) (envCons (zfNat t.1) ρ))

@[simp] theorem env3_zero (t : ℕ × ℕ × ℕ) (ρ : ℕ → ZFSet.{u}) : env3 t ρ 0 = zfNat t.2.2 := rfl
@[simp] theorem env3_one (t : ℕ × ℕ × ℕ) (ρ : ℕ → ZFSet.{u}) : env3 t ρ 1 = zfNat t.2.1 := rfl
@[simp] theorem env3_two (t : ℕ × ℕ × ℕ) (ρ : ℕ → ZFSet.{u}) : env3 t ρ 2 = zfNat t.1 := rfl
@[simp] theorem env3_add_three (t : ℕ × ℕ × ℕ) (ρ : ℕ → ZFSet.{u}) (n : ℕ) :
    env3 t ρ (n + 3) = ρ n := rfl

/-- Some triple. -/
def ex3 (w : ℕ) (φ : UF) : UF := bex w (bex (w + 1) (bex (w + 2) φ))

/-- All triples. -/
def all3 (w : ℕ) (φ : UF) : UF := ball w (ball (w + 1) (ball (w + 2) φ))

theorem ex3_iff {T : Set ZFSet.{u}} (w : ℕ) (φ : UF) (ρ : ℕ → ZFSet.{u})
    (hw : ρ w = ZFSet.omega) : (ex3 w φ).eval T ρ ↔ ∃ t : ℕ × ℕ × ℕ, φ.eval T (env3 t ρ) := by
  simp only [ex3, UF.eval_bex, envCons_succ, hw]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, h⟩
    obtain ⟨a, rfl⟩ := mem_omega_iff.mp ha
    obtain ⟨b, rfl⟩ := mem_omega_iff.mp hb
    obtain ⟨c, rfl⟩ := mem_omega_iff.mp hc
    exact ⟨(a, b, c), h⟩
  · rintro ⟨t, h⟩
    exact ⟨_, zfNat_mem_omega _, _, zfNat_mem_omega _, _, zfNat_mem_omega _, h⟩

theorem all3_iff {T : Set ZFSet.{u}} (w : ℕ) (φ : UF) (ρ : ℕ → ZFSet.{u})
    (hw : ρ w = ZFSet.omega) : (all3 w φ).eval T ρ ↔ ∀ t : ℕ × ℕ × ℕ, φ.eval T (env3 t ρ) := by
  simp only [all3, UF.eval_ball, envCons_succ, hw]
  constructor
  · intro h t
    exact h _ (zfNat_mem_omega _) _ (zfNat_mem_omega _) _ (zfNat_mem_omega _)
  · intro h a ha b hb c hc
    obtain ⟨a, rfl⟩ := mem_omega_iff.mp ha
    obtain ⟨b, rfl⟩ := mem_omega_iff.mp hb
    obtain ⟨c, rfl⟩ := mem_omega_iff.mp hc
    exact h (a, b, c)

/-- Some numeral (a bounded quantifier over `ω` at index `w`). -/
def exN (w : ℕ) (φ : UF) : UF := bex w φ

/-- All numerals. -/
def allN (w : ℕ) (φ : UF) : UF := ball w φ

theorem bexN_iff {T : Set ZFSet.{u}} (w : ℕ) (φ : UF) (ρ : ℕ → ZFSet.{u})
    (hw : ρ w = ZFSet.omega) :
    (bex w φ).eval T ρ ↔ ∃ n : ℕ, φ.eval T (envCons (zfNat n) ρ) := by
  simp only [UF.eval_bex, hw]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨a, rfl⟩ := mem_omega_iff.mp ha
    exact ⟨a, h⟩
  · rintro ⟨n, h⟩
    exact ⟨_, zfNat_mem_omega _, h⟩

theorem ballN_iff {T : Set ZFSet.{u}} (w : ℕ) (φ : UF) (ρ : ℕ → ZFSet.{u})
    (hw : ρ w = ZFSet.omega) :
    (ball w φ).eval T ρ ↔ ∀ n : ℕ, φ.eval T (envCons (zfNat n) ρ) := by
  simp only [UF.eval_ball, hw]
  constructor
  · intro h n
    exact h _ (zfNat_mem_omega _)
  · intro h a ha
    obtain ⟨a, rfl⟩ := mem_omega_iff.mp ha
    exact h a

theorem exN_iff {T : Set ZFSet.{u}} (w : ℕ) (φ : UF) (ρ : ℕ → ZFSet.{u})
    (hw : ρ w = ZFSet.omega) :
    (exN w φ).eval T ρ ↔ ∃ n : ℕ, φ.eval T (envCons (zfNat n) ρ) := bexN_iff w φ ρ hw

theorem allN_iff {T : Set ZFSet.{u}} (w : ℕ) (φ : UF) (ρ : ℕ → ZFSet.{u})
    (hw : ρ w = ZFSet.omega) :
    (allN w φ).eval T ρ ↔ ∀ n : ℕ, φ.eval T (envCons (zfNat n) ρ) := ballN_iff w φ ρ hw

/-! ## Membership of triples in codes -/

theorem en_triple (t : ℕ × ℕ × ℕ) :
    en.{u} t = zfNat (Nat.pair t.1 (Nat.pair t.2.1 t.2.2)) := rfl

/-- `(a, b, c) ∈ rd x`; variables `w a b c x`. -/
def tmT : UF :=
  bex 0 (and (eqF (.var 0) (.pair (.var 2) (.pair (.var 3) (.var 4))) 1) (mem 0 5))

theorem tmT_iff {T : Set ZFSet.{u}} [TransitiveModel T] (ρ : ℕ → ZFSet.{u}) {a b c : ℕ}
    (hw : ρ 0 = ZFSet.omega) (ha : ρ 1 = zfNat a) (hb : ρ 2 = zfNat b) (hc : ρ 3 = zfNat c) :
    tmT.eval T ρ ↔ en (a, b, c) ∈ ρ 4 := by
  simp only [tmT, UF.eval_and, UF.eval_mem]
  rw [bexN_iff _ _ _ hw]
  constructor
  · rintro ⟨n, hn, hmem⟩
    rw [eqF_iff _ _ _ _ (fun i => [n, 0, a, b, c].getD i 0) (by simpa using hw) (by
      intro i hi
      simp only [ATm.vs, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp [ha, hb, hc])] at hn
    simp only [ATm.ev, List.getD_cons_zero, List.getD_cons_succ] at hn
    rw [en_triple]
    simpa [hn] using hmem
  · intro h
    refine ⟨Nat.pair a (Nat.pair b c), ?_, h⟩
    rw [eqF_iff _ _ _ _ (fun i => [Nat.pair a (Nat.pair b c), 0, a, b, c].getD i 0)
      (by simpa using hw) (by
      intro i hi
      simp only [ATm.vs, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp [ha, hb, hc])]
    simp [ATm.ev]

theorem tmT_iff' {T : Set ZFSet.{u}} [TransitiveModel T] (σ : ℕ → ZFSet.{u})
    (hw : σ 0 = ZFSet.omega) (h1 : σ 1 ∈ ZFSet.omega) (h2 : σ 2 ∈ ZFSet.omega)
    (h3 : σ 3 ∈ ZFSet.omega) :
    tmT.eval T σ ↔ en (natOf (σ 1), natOf (σ 2), natOf (σ 3)) ∈ σ 4 :=
  tmT_iff σ hw (zfNat_natOf h1).symm (zfNat_natOf h2).symm (zfNat_natOf h3).symm

/-! ## Dyadic triples as terms -/

/-- Triples of terms, naming dyadic rationals `(a - b) / 2^n`. -/
abbrev DTm := ATm × ATm × ATm

/-- The triple of variables `i + 2`, `i + 1`, `i` (as bound by `ex3`/`all3`). -/
def tv (i : ℕ) : DTm := (.var (i + 2), .var (i + 1), .var i)

/-- The term `2`. -/
def two : ATm := .succ (.succ .zero)

/-- The term `2 ^ a`. -/
def p2 (a : ATm) : ATm := .pow two a

/-- The value of a triple of terms. -/
def DTm.ev (ν : ℕ → ℕ) (u : DTm) : ℕ × ℕ × ℕ := (u.1.ev ν, u.2.1.ev ν, u.2.2.ev ν)

/-- The variables of a triple of terms. -/
def DTm.vs (u : DTm) : List ℕ := u.1.vs ++ u.2.1.vs ++ u.2.2.vs

@[simp] theorem tv_ev (ν : ℕ → ℕ) (i : ℕ) : DTm.ev ν (tv i) = (ν (i + 2), ν (i + 1), ν i) := rfl
@[simp] theorem tv_vs (i : ℕ) : DTm.vs (tv i) = [i + 2, i + 1, i] := rfl

/-- `dy u < dy v`. -/
def dyLtD (u v : DTm) (w : ℕ) : UF :=
  ltF (.add (.mul u.1 (p2 v.2.2)) (.mul v.2.1 (p2 u.2.2)))
    (.add (.mul v.1 (p2 u.2.2)) (.mul u.2.1 (p2 v.2.2))) w

/-- `dy u ≤ dy v`. -/
def dyLeD (u v : DTm) (w : ℕ) : UF := not (dyLtD v u w)

theorem dyLtD_iff {T : Set ZFSet.{u}} [TransitiveModel T] (u v : DTm) (w : ℕ)
    (ρ : ℕ → ZFSet.{u}) (hw : ρ w = ZFSet.omega) (hv : ∀ i ∈ u.vs ++ v.vs, ρ i ∈ ZFSet.omega) :
    (dyLtD u v w).eval T ρ ↔ dy (u.ev (fun i => natOf (ρ i))) < dy (v.ev (fun i => natOf (ρ i))) := by
  rw [dyLtD, ltF_iff _ _ _ _ (fun i => natOf (ρ i)) hw, dy_lt_iff]
  · simp [ATm.ev, DTm.ev, p2, two]
  · intro i hi
    refine (zfNat_natOf (hv i ?_)).symm
    simp only [ATm.vs, DTm.vs, p2, two, List.mem_append, List.append_nil, List.nil_append]
      at hi ⊢
    tauto

theorem dyLeD_iff {T : Set ZFSet.{u}} [TransitiveModel T] (u v : DTm) (w : ℕ)
    (ρ : ℕ → ZFSet.{u}) (hw : ρ w = ZFSet.omega) (hv : ∀ i ∈ u.vs ++ v.vs, ρ i ∈ ZFSet.omega) :
    (dyLeD u v w).eval T ρ ↔ dy (u.ev (fun i => natOf (ρ i))) ≤ dy (v.ev (fun i => natOf (ρ i))) := by
  rw [dyLeD, UF.eval_not, dyLtD_iff v u w ρ hw (fun i hi => hv i (by
    simp only [List.mem_append] at hi ⊢; tauto)), not_lt]

/-! ## Cuts -/

/-- The sets of triples that are cuts: nonempty, proper, downward closed and open. -/
def IsCutSet (C : Set (ℕ × ℕ × ℕ)) : Prop :=
  C.Nonempty ∧ (∃ t, t ∉ C) ∧ (∀ t s, dy s ≤ dy t → t ∈ C → s ∈ C) ∧
    (∀ t ∈ C, ∃ s ∈ C, dy t < dy s)

theorem isCutSet_cut (x : ℝ) : IsCutSet (cut x) := by
  refine ⟨cut_nonempty x, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := exists_lt_dy x
    exact ⟨t, fun h => absurd (lt_trans ht (mem_cut.mp h)) (lt_irrefl _)⟩
  · intro t s hst ht
    exact lt_of_le_of_lt hst ht
  · intro t ht
    obtain ⟨s, h1, h2⟩ := exists_dy_btwn (mem_cut.mp ht)
    exact ⟨s, h2, h1⟩

theorem isCutSet_iff {C : Set (ℕ × ℕ × ℕ)} : IsCutSet C ↔ ∃ x, C = cut x := by
  constructor
  · rintro ⟨⟨t₀, ht₀⟩, ⟨t₁, ht₁⟩, hdown, hopen⟩
    have hbdd : ∀ s ∈ C, dy s < dy t₁ := fun s hs => by
      by_contra h
      exact ht₁ (hdown s t₁ (not_lt.mp h) hs)
    have hB : BddAbove (dy '' C) := ⟨dy t₁, by rintro _ ⟨s, hs, rfl⟩; exact (hbdd s hs).le⟩
    have hne : (dy '' C).Nonempty := ⟨_, t₀, ht₀, rfl⟩
    refine ⟨cutVal C, Set.ext fun s => ?_⟩
    rw [mem_cut, cutVal]
    constructor
    · intro hs
      obtain ⟨s', hs', hlt⟩ := hopen s hs
      exact lt_of_lt_of_le hlt (le_csSup hB ⟨s', hs', rfl⟩)
    · intro hs
      obtain ⟨_, ⟨s', hs', rfl⟩, hlt⟩ := (lt_csSup_iff hB hne).mp hs
      exact hdown s' s hlt.le hs'
  · rintro ⟨x, rfl⟩
    exact isCutSet_cut x

/-- A subset of `ω` is the set of codes of the triples it contains. -/
theorem st_rd_of_subset {z : ZFSet.{u}} (hz : z ⊆ ZFSet.omega) :
    st (rd (ℕ × ℕ × ℕ) z) = z := by
  ext n
  rw [mem_st]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hn
    exact ⟨de (ℕ × ℕ × ℕ) n, show en (de _ n) ∈ z by rwa [en_de (hz hn)], (en_de (hz hn)).symm⟩

/-- Codes of reals are the subsets of `ω` whose triples form a cut. -/
theorem isRealCode_iff {z : ZFSet.{u}} :
    IsRealCode z ↔ z ⊆ ZFSet.omega ∧ IsCutSet (rd (ℕ × ℕ × ℕ) z) := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨realCode_subset_omega x, ?_⟩
    rw [realCode, rd_st]
    exact isCutSet_cut x
  · rintro ⟨hz, hC⟩
    obtain ⟨x, hx⟩ := isCutSet_iff.mp hC
    exact ⟨x, by rw [realCode, ← hx, st_rd_of_subset hz]⟩

/-! ## Codes of reals -/

/-- `z` is the code of a real; variables `w z`. -/
def realT : UF :=
  and (ball 1 (mem 0 1)) (and (ex3 0 (tmT.at_ [3, 2, 1, 0, 4]))
    (and (ex3 0 (not (tmT.at_ [3, 2, 1, 0, 4])))
      (and (all3 0 (all3 3 (imp (dyLeD (tv 0) (tv 3) 6)
        (imp (tmT.at_ [6, 5, 4, 3, 7]) (tmT.at_ [6, 2, 1, 0, 7])))))
      (all3 0 (imp (tmT.at_ [3, 2, 1, 0, 4])
        (ex3 3 (and (tmT.at_ [6, 2, 1, 0, 7]) (dyLtD (tv 3) (tv 0) 6))))))))

/-! ## The ring operations -/

/-- The sum of dyadic triples, as terms (`dyAdd`). -/
def dyAddD (t s : DTm) : DTm :=
  (.add (.mul t.1 (p2 s.2.2)) (.mul s.1 (p2 t.2.2)),
    .add (.mul t.2.1 (p2 s.2.2)) (.mul s.2.1 (p2 t.2.2)), .add t.2.2 s.2.2)

/-- The product of dyadic triples, as terms (`dyMul`). -/
def dyMulD (t s : DTm) : DTm :=
  (.add (.mul t.1 s.1) (.mul t.2.1 s.2.1), .add (.mul t.1 s.2.1) (.mul t.2.1 s.1),
    .add t.2.2 s.2.2)

/-- The negative of a dyadic triple, as terms (`dyNeg`). -/
def dyNegD (t : DTm) : DTm := (t.2.1, t.1, t.2.2)

/-- The triple `(1, 0, 0)`, naming `1`. -/
def oneD : DTm := (.succ .zero, .zero, .zero)

@[simp] theorem dyAddD_ev (ν : ℕ → ℕ) (t s : DTm) :
    DTm.ev ν (dyAddD t s) = dyAdd (t.ev ν) (s.ev ν) := by
  simp [DTm.ev, dyAddD, dyAdd, ATm.ev, p2, two]

@[simp] theorem dyMulD_ev (ν : ℕ → ℕ) (t s : DTm) :
    DTm.ev ν (dyMulD t s) = dyMul (t.ev ν) (s.ev ν) := by
  simp [DTm.ev, dyMulD, dyMul, ATm.ev]

@[simp] theorem dyNegD_ev (ν : ℕ → ℕ) (t : DTm) : DTm.ev ν (dyNegD t) = dyNeg (t.ev ν) := rfl

@[simp] theorem oneD_ev (ν : ℕ → ℕ) : DTm.ev ν oneD = (1, 0, 0) := rfl

@[simp] theorem dyAddD_vs (t s : DTm) :
    DTm.vs (dyAddD t s) = t.1.vs ++ s.2.2.vs ++ (s.1.vs ++ t.2.2.vs) ++
      (t.2.1.vs ++ s.2.2.vs ++ (s.2.1.vs ++ t.2.2.vs)) ++ (t.2.2.vs ++ s.2.2.vs) := by
  simp [DTm.vs, dyAddD, ATm.vs, p2, two]

@[simp] theorem dyMulD_vs (t s : DTm) :
    DTm.vs (dyMulD t s) = t.1.vs ++ s.1.vs ++ (t.2.1.vs ++ s.2.1.vs) ++
      (t.1.vs ++ s.2.1.vs ++ (t.2.1.vs ++ s.1.vs)) ++ (t.2.2.vs ++ s.2.2.vs) := by
  simp [DTm.vs, dyMulD, ATm.vs]

@[simp] theorem dyNegD_vs (t : DTm) : DTm.vs (dyNegD t) = t.2.1.vs ++ t.1.vs ++ t.2.2.vs := rfl

@[simp] theorem oneD_vs : DTm.vs oneD = [] := rfl

theorem dy_one_zero_zero : dy (1, 0, 0) = 1 := by simp [dy]

/-- Unfold formulas over numerals and triples, with the semantic lemmas of the atoms. -/
syntax "ur_simp" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| ur_simp $[$loc]?) => `(tactic| simp (disch := simp [*, zfNat_mem_omega,
      List.getD_cons_zero, List.getD_cons_succ, DTm.vs, ATm.vs, tv, dyAddD, dyMulD, dyNegD, oneD, p2,
      two]) only [UF.eval_mem,
      UF.eval_eq, UF.eval_not, UF.eval_and, UF.eval_or, UF.eval_imp, UF.eval_iff, UF.eval_at,
      UF.eval_bex, UF.eval_ball, UF.eval_ex, UF.eval_all,
      List.getD_cons_zero, List.getD_cons_succ, envCons_zero, envCons_succ, env3_zero, env3_one,
      env3_two, env3_add_three, ex3_iff, all3_iff, exN_iff, allN_iff, tmT_iff', dyLtD_iff,
      dyLeD_iff, natOf_zfNat, tv_ev, dyAddD_ev, dyMulD_ev, dyNegD_ev, oneD_ev, Prod.mk.eta, zfNat_mem_omega, Nat.reduceAdd, Nat.zero_add]
      $[$loc]?)

theorem realT_iff {T : Set ZFSet.{u}} [TransitiveModel T] (ρ : ℕ → ZFSet.{u})
    (hw : ρ 0 = ZFSet.omega) : realT.eval T ρ ↔ IsRealCode (ρ 1) := by
  simp only [realT]
  ur_simp
  rw [hw, isRealCode_iff, IsCutSet]
  rfl

/-- `z` codes `x + y`; variables `w x y z`. -/
def sumT : UF :=
  all3 0 (iff (tmT.at_ [3, 2, 1, 0, 6]) (ex3 3 (and (tmT.at_ [6, 2, 1, 0, 7])
    (ex3 6 (and (tmT.at_ [9, 2, 1, 0, 11]) (dyLtD (tv 6) (dyAddD (tv 3) (tv 0)) 9))))))

/-- `z` codes `-x`; variables `w x z`. -/
def negT : UF :=
  all3 0 (iff (tmT.at_ [3, 2, 1, 0, 5]) (ex3 3 (and (not (tmT.at_ [6, 2, 1, 0, 7]))
    (dyLtD (tv 3) (dyNegD (tv 0)) 6))))

/-- `z` codes `x * y`; variables `w x y z`. -/
def prodT : UF :=
  all3 0 (iff (tmT.at_ [3, 2, 1, 0, 6]) (ex3 3 (and (tmT.at_ [6, 2, 1, 0, 7])
    (ex3 6 (and (not (tmT.at_ [9, 2, 1, 0, 10]))
      (ex3 9 (and (tmT.at_ [12, 2, 1, 0, 14])
        (ex3 12 (and (not (tmT.at_ [15, 2, 1, 0, 17]))
          (and (dyLtD (tv 12) (dyMulD (tv 9) (tv 3)) 15)
            (and (dyLtD (tv 12) (dyMulD (tv 9) (tv 0)) 15)
              (and (dyLtD (tv 12) (dyMulD (tv 6) (tv 3)) 15)
                (dyLtD (tv 12) (dyMulD (tv 6) (tv 0)) 15)))))))))))))

/-- `z` codes `1`; variables `w z`. -/
def unitT : UF := all3 0 (iff (tmT.at_ [3, 2, 1, 0, 4]) (dyLtD (tv 0) oneD 3))

section Ops

variable {T : Set ZFSet.{u}} [TransitiveModel T]

theorem sumT_iff (σ : ℕ → ZFSet.{u}) (hw : σ 0 = ZFSet.omega) :
    sumT.eval T σ ↔ ∀ r, (en r ∈ σ 3 ↔ ∃ t, en t ∈ σ 1 ∧ ∃ s, en s ∈ σ 2 ∧
      dy r < dy (dyAdd t s)) := by
  simp only [sumT]
  ur_simp

theorem negT_iff (σ : ℕ → ZFSet.{u}) (hw : σ 0 = ZFSet.omega) :
    negT.eval T σ ↔ ∀ r, (en r ∈ σ 2 ↔ ∃ s, en s ∉ σ 1 ∧ dy r < dy (dyNeg s)) := by
  simp only [negT]
  ur_simp

theorem prodT_iff (σ : ℕ → ZFSet.{u}) (hw : σ 0 = ZFSet.omega) :
    prodT.eval T σ ↔ ∀ r, (en r ∈ σ 3 ↔ ∃ t, en t ∈ σ 1 ∧ ∃ t', en t' ∉ σ 1 ∧
      ∃ s, en s ∈ σ 2 ∧ ∃ s', en s' ∉ σ 2 ∧
      dy r < dy (dyMul t s) ∧ dy r < dy (dyMul t s') ∧ dy r < dy (dyMul t' s) ∧
      dy r < dy (dyMul t' s')) := by
  simp only [prodT]
  ur_simp

theorem unitT_iff (σ : ℕ → ZFSet.{u}) (hw : σ 0 = ZFSet.omega) :
    unitT.eval T σ ↔ ∀ r, (en r ∈ σ 1 ↔ dy r < 1) := by
  simp only [unitT]
  ur_simp
  simp only [dy_one_zero_zero]

end Ops

/-! ## Operations on codes of reals -/

theorem en_mem_realCode (r : ℕ × ℕ × ℕ) (a : ℝ) : en.{u} r ∈ realCode.{u} a ↔ dy r < a := by
  rw [realCode, en_mem_st, mem_cut]

theorem dy_lt_iff_eq {c d : ℝ} : (∀ r, dy r < c ↔ dy r < d) ↔ c = d :=
  ⟨fun h => cut_injective (Set.ext fun r => h r), fun h r => h ▸ Iff.rfl⟩

theorem sum_codes (a b c : ℝ) :
    (∀ r, (en.{u} r ∈ realCode.{u} c ↔ ∃ t, en.{u} t ∈ realCode.{u} a ∧
      ∃ s, en.{u} s ∈ realCode.{u} b ∧ dy r < dy (dyAdd t s))) ↔ c = a + b := by
  simp only [en_mem_realCode]
  rw [← dy_lt_iff_eq]
  refine forall_congr' fun r => iff_congr Iff.rfl ?_
  have h := Set.ext_iff.mp (cut_add a b) r
  simp only [mem_cut, Set.mem_ofPred_eq] at h
  rw [h]

theorem neg_codes (a c : ℝ) :
    (∀ r, (en.{u} r ∈ realCode.{u} c ↔ ∃ s, en.{u} s ∉ realCode.{u} a ∧ dy r < dy (dyNeg s))) ↔
      c = -a := by
  simp only [en_mem_realCode]
  rw [← dy_lt_iff_eq]
  refine forall_congr' fun r => iff_congr Iff.rfl ?_
  have h := Set.ext_iff.mp (cut_neg a) r
  simp only [mem_cut, Set.mem_ofPred_eq] at h
  rw [h]

theorem mul_codes (a b c : ℝ) :
    (∀ r, (en.{u} r ∈ realCode.{u} c ↔ ∃ t, en.{u} t ∈ realCode.{u} a ∧
      ∃ t', en.{u} t' ∉ realCode.{u} a ∧ ∃ s, en.{u} s ∈ realCode.{u} b ∧
      ∃ s', en.{u} s' ∉ realCode.{u} b ∧
      dy r < dy (dyMul t s) ∧ dy r < dy (dyMul t s') ∧ dy r < dy (dyMul t' s) ∧
      dy r < dy (dyMul t' s'))) ↔ c = a * b := by
  simp only [en_mem_realCode]
  rw [← dy_lt_iff_eq]
  refine forall_congr' fun r => iff_congr Iff.rfl ?_
  have h := Set.ext_iff.mp (cut_mul a b) r
  simp only [mem_cut, Set.mem_ofPred_eq] at h
  rw [h]

theorem one_codes (c : ℝ) : (∀ r, (en.{u} r ∈ realCode.{u} c ↔ dy r < 1)) ↔ c = 1 := by
  simp only [en_mem_realCode]
  exact dy_lt_iff_eq

/-- The sets of codes of subrings of `ℝ`, in first-order terms of the codes. -/
theorem ring_codes_iff (R : ZFSet.{u}) :
    ((∀ x ∈ R, IsRealCode x) ∧ (∃ z ∈ R, ∀ r, (en r ∈ z ↔ dy r < 1)) ∧
      (∀ x ∈ R, ∃ z ∈ R, ∀ r, (en r ∈ z ↔ ∃ s, en s ∉ x ∧ dy r < dy (dyNeg s))) ∧
      (∀ x ∈ R, ∀ y ∈ R,
        (∃ z ∈ R, ∀ r, (en r ∈ z ↔ ∃ t, en t ∈ x ∧ ∃ s, en s ∈ y ∧ dy r < dy (dyAdd t s))) ∧
        (∃ z ∈ R, ∀ r, (en r ∈ z ↔ ∃ t, en t ∈ x ∧ ∃ t', en t' ∉ x ∧ ∃ s, en s ∈ y ∧
          ∃ s', en s' ∉ y ∧ dy r < dy (dyMul t s) ∧ dy r < dy (dyMul t s') ∧
          dy r < dy (dyMul t' s) ∧ dy r < dy (dyMul t' s'))))) ↔
      ∃ S : Subring ℝ, R = E1154.CTM.codeSet (S : Set ℝ) := by
  constructor
  · rintro ⟨hreal, ⟨z₁, hz₁, h₁⟩, hneg, hop⟩
    have one : realCode.{u} 1 ∈ R := by
      obtain ⟨c, rfl⟩ := hreal z₁ hz₁
      rwa [(one_codes c).mp h₁] at hz₁
    have neg : ∀ a, realCode.{u} a ∈ R → realCode.{u} (-a) ∈ R := fun a ha => by
      obtain ⟨z, hz, h⟩ := hneg _ ha
      obtain ⟨c, rfl⟩ := hreal z hz
      rwa [(neg_codes a c).mp h] at hz
    have add : ∀ a b, realCode.{u} a ∈ R → realCode.{u} b ∈ R → realCode.{u} (a + b) ∈ R :=
      fun a b ha hb => by
        obtain ⟨z, hz, h⟩ := (hop _ ha _ hb).1
        obtain ⟨c, rfl⟩ := hreal z hz
        rwa [(sum_codes a b c).mp h] at hz
    have mul : ∀ a b, realCode.{u} a ∈ R → realCode.{u} b ∈ R → realCode.{u} (a * b) ∈ R :=
      fun a b ha hb => by
        obtain ⟨z, hz, h⟩ := (hop _ ha _ hb).2
        obtain ⟨c, rfl⟩ := hreal z hz
        rwa [(mul_codes a b c).mp h] at hz
    let S : Subring ℝ :=
      { carrier := realsOf R
        mul_mem' := fun {a b} ha hb => mul a b ha hb
        one_mem' := one
        add_mem' := fun {a b} ha hb => add a b ha hb
        zero_mem' := by
          have h := add 1 (-1) one (neg 1 one)
          rwa [add_neg_cancel] at h
        neg_mem' := fun {a} ha => neg a ha }
    exact ⟨S, (codeSet_realsOf hreal).symm⟩
  · rintro ⟨S, rfl⟩
    have code : ∀ z ∈ E1154.CTM.codeSet.{u} (S : Set ℝ), ∃ a ∈ S, z = realCode a := fun z hz =>
      mem_codeSet.mp hz
    refine ⟨fun z hz => ?_, ⟨realCode 1, realCode_mem_codeSet.mpr S.one_mem, (one_codes 1).mpr rfl⟩,
      fun x hx => ?_, fun x hx y hy => ?_⟩
    · obtain ⟨a, -, rfl⟩ := code z hz
      exact ⟨a, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := code x hx
      exact ⟨realCode (-a), realCode_mem_codeSet.mpr (S.neg_mem ha), (neg_codes a _).mpr rfl⟩
    · obtain ⟨a, ha, rfl⟩ := code x hx
      obtain ⟨b, hb, rfl⟩ := code y hy
      exact ⟨⟨realCode (a + b), realCode_mem_codeSet.mpr (S.add_mem ha hb),
        (sum_codes a b _).mpr rfl⟩, ⟨realCode (a * b), realCode_mem_codeSet.mpr (S.mul_mem ha hb),
        (mul_codes a b _).mpr rfl⟩⟩

/-- `r` is the set of codes of a subring of `ℝ`; variables `w r`. -/
def ringT : UF :=
  and (ball 1 (realT.at_ [1, 0])) (and (bex 1 (unitT.at_ [1, 0]))
    (and (ball 1 (bex 2 (negT.at_ [2, 1, 0])))
      (ball 1 (ball 2 (and (bex 3 (sumT.at_ [3, 2, 1, 0])) (bex 3 (prodT.at_ [3, 2, 1, 0])))))))

theorem ringT_iff {T : Set ZFSet.{u}} [TransitiveModel T] (ρ : ℕ → ZFSet.{u})
    (hw : ρ 0 = ZFSet.omega) :
    ringT.eval T ρ ↔ ∃ S : Subring ℝ, ρ 1 = E1154.CTM.codeSet (S : Set ℝ) := by
  rw [← ring_codes_iff]
  simp only [ringT]
  simp (disch := simp [*]) only [UF.eval_and, UF.eval_ball, UF.eval_bex, UF.eval_at,
    realT_iff, unitT_iff, negT_iff, sumT_iff, prodT_iff, List.getD_cons_zero,
    List.getD_cons_succ, envCons_zero, envCons_succ]

end ForcingToolkit.CTM
