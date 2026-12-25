/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import E1154.CTM.MauldinVendor
import E1154.CTM.MauldinCollapse
import E1154.CTM.Interfaces

/-!
# WP4: a countable transitive model in which the #1154 dichotomy fails

For every `0 < s < 1` there is a countable transitive model `N` of ZFC and a subfield `F` of `ℝ`
whose code set belongs to `N` and whose dimension computed in `N` (`codeDimIn`, WP1) is `s`
(`exists_ctm_subfield_codeDim`). Hence `¬ DichotomyIn N` for some countable transitive model `N`
(`exists_ctm_not_dichotomyIn`), and any sentence implying the dichotomy in every countable
transitive model fails in one (`exists_ctm_not_satisfies`, the `model_not` field of
`IndependentOfZFC`).

## Construction

Let `H = mauldinHull s ∪ ℚ`, a set of Hausdorff dimension at most `s` (Mauldin's `G_δ` hull,
vendored in `MauldinVendor`). The conditions are the code sets of the countable subfields of `ℝ`
contained in `H`, ordered by inclusion; increasing sequences are bounded (their union), and the
code set of the prime field is the least condition. The tasks are the codes `t` of line codes
`c` of exponent `b < s`; a condition meets the task `t` if it contains a real outside the limsup
set of `c`. Every condition can be extended to meet a task: this is Mauldin's extension step
(`MauldinVendor.exists_extension`), since the limsup set of `c` has dimension at most `b < s`.

`ForcingToolkit.CTM.Collapse.exists_ctm_generic_union` gives a countable transitive model `N`
containing the union `R` of a directed family of conditions meeting every task of `N`, and
containing the covering codes of `H` of every rational exponent `b > s`. The reals coded in `R` form
a subfield `F ⊆ H`:

* every rational `b > s` is the exponent of a code in `N` whose limsup set covers `F`;
* no code in `N` of exponent `b < s` covers `F`, since its task is met by a real of `F` outside
  its limsup set.

So `codeDimIn N F = s`. No continuum hypothesis and no internal transfinite recursion is used.

## Search record (25 Dec 2026)

Mathlib: `Subfield.coe_iSup_of_directed`, `Monotone.directed_le`, `dimH_union`,
`Set.Countable.dimH_zero`, `ENNReal.lt_iff_exists_rat_btwn`. WP1 (`E1154.CTM.Reals`,
`DimensionCode`, `Interfaces`): `realCode`, `codeSet`, `realsOf`, `codeSet_realsOf`, `SetIn`,
`LineCodeIn`, `codeDimIn`, `codeDim_le_of_code`, `DichotomyIn`, `lineGraph_injective`. Core
(`E1154.Codes`): `code_of_dimH_lt_line`, `dimH_line_code_le`. topology-by-example `bc1c08a`:
`FilterMiller.st_subset`, `FilterMiller.rd_st`. ChironTheCentaur/formal-conjectures-proofs
`3ebbe22` (vendored): the hull and the extension step. `gh search code` "Mauldin" "subfield"
"Hausdorff": no internal (model-relative) version of Mauldin's theorem.
-/

open Set MeasureTheory
open scoped ENNReal

universe u

namespace E1154.CTM.Mauldin

open TopologyByExample.Forcing

/-- The ambient set of the construction: Mauldin's hull together with the rationals. -/
noncomputable def hullQ (s : ℝ) : Set ℝ := MauldinVendor.mauldinHull s ∪ Set.range ((↑) : ℚ → ℝ)

theorem dimH_hullQ_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    dimH (hullQ s) ≤ ENNReal.ofReal s := by
  unfold hullQ
  rw [dimH_union]
  refine max_le (MauldinVendor.dimH_mauldinHull_le hs0 hs1) ?_
  rw [(Set.countable_range _).dimH_zero]
  exact zero_le

/-- The prime field is countable and contained in the rationals. -/
theorem bot_subset_range : ((⊥ : Subfield ℝ) : Set ℝ) ⊆ Set.range ((↑) : ℚ → ℝ) := by
  intro x hx
  have h := (bot_le : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange) hx
  rw [RingHom.mem_fieldRange] at h
  obtain ⟨q, rfl⟩ := h
  exact ⟨q, rfl⟩

/-! ### Code sets of sets of reals -/

theorem codeSet_mem_powerset_powerset (S : Set ℝ) :
    codeSet.{u} S ∈ ZFSet.powerset (ZFSet.powerset ZFSet.omega) :=
  ZFSet.mem_powerset.mpr fun z hz => by
    obtain ⟨x, -, rfl⟩ := mem_codeSet.mp hz
    exact realCode_mem_powerset x

theorem codeSet_mono_iff {S T : Set ℝ} : codeSet.{u} S ⊆ codeSet.{u} T ↔ S ⊆ T := by
  constructor
  · intro h x hx
    exact realCode_mem_codeSet.mp (h (realCode_mem_codeSet.mpr hx))
  · intro h z hz
    obtain ⟨x, hx, rfl⟩ := mem_codeSet.mp hz
    exact realCode_mem_codeSet.mpr (h hx)

theorem codeSet_countable {S : Set ℝ} (hS : S.Countable) :
    Set.Countable {z : ZFSet.{u} | z ∈ codeSet.{u} S} := by
  refine (hS.image realCode.{u}).mono fun z hz => ?_
  have hz' : z ∈ codeSet.{u} S := hz
  obtain ⟨x, hx, rfl⟩ := mem_codeSet.mp hz'
  exact ⟨x, hx, rfl⟩

/-- The code of a line code, as in `LineCodeIn`. -/
def lineCodeZF (c : LineCode) : ZFSet.{u} := FilterMiller.st.{u} (lineGraph c)

theorem lineCodeZF_subset_omega (c : LineCode) : lineCodeZF.{u} c ⊆ ZFSet.omega :=
  FilterMiller.st_subset _

theorem lineCodeZF_injective : Function.Injective lineCodeZF.{u} := by
  intro c c' h
  apply lineGraph_injective
  have h' : FilterMiller.st.{u} (lineGraph c) = FilterMiller.st.{u} (lineGraph c') := h
  rw [← FilterMiller.rd_st.{u} (lineGraph c), h', FilterMiller.rd_st]

theorem lineCodeIn_iff_lineCodeZF {N : Set ZFSet.{u}} {c : LineCode} :
    LineCodeIn N c ↔ lineCodeZF.{u} c ∈ N :=
  Iff.rfl

/-! ### Conditions, tasks and the sets meeting them -/

/-- The conditions: code sets of the countable subfields of `ℝ` contained in `hullQ s`. -/
def condsM (s : ℝ) : ZFSet.{u} :=
  ZFSet.sep (fun q => ∃ K : Subfield ℝ, (K : Set ℝ).Countable ∧ (K : Set ℝ) ⊆ hullQ s ∧
    q = codeSet (K : Set ℝ)) (ZFSet.powerset (ZFSet.powerset ZFSet.omega))

theorem mem_condsM {s : ℝ} {q : ZFSet.{u}} : q ∈ condsM.{u} s ↔
    ∃ K : Subfield ℝ, (K : Set ℝ).Countable ∧ (K : Set ℝ) ⊆ hullQ s ∧
      q = codeSet (K : Set ℝ) := by
  unfold condsM
  rw [ZFSet.mem_sep]
  constructor
  · exact fun h => h.2
  · rintro ⟨K, hK, hKs, rfl⟩
    exact ⟨codeSet_mem_powerset_powerset _, K, hK, hKs, rfl⟩

/-- The tasks: codes of line codes of exponent `b < s`. -/
def IsTaskM (s : ℝ) (t : ZFSet.{u}) : Prop :=
  ∃ (c : LineCode) (b : ℝ), t = lineCodeZF c ∧ 0 ≤ b ∧ b < s ∧ HasExponent c b

/-- A condition `q` meets the task `t` if it contains a real outside the limsup set of the line
code coded by `t`. -/
def MeetsM (t q : ZFSet.{u}) : Prop :=
  ∃ x : ℝ, realCode x ∈ q ∧ ∀ c : LineCode, t = lineCodeZF c → x ∉ limsupSet cell1 c

/-- The pairs `(t, q)` such that `q` meets `t`. -/
def meetSetM (s : ℝ) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ t q, p = ZFSet.pair t q ∧ MeetsM t q)
    (ZFSet.prod (ZFSet.powerset ZFSet.omega) (condsM s))

theorem pair_mem_meetSetM {s : ℝ} {t q : ZFSet.{u}} :
    ZFSet.pair t q ∈ meetSetM.{u} s ↔
      (t ∈ ZFSet.powerset ZFSet.omega ∧ q ∈ condsM.{u} s) ∧ MeetsM t q := by
  unfold meetSetM
  rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨h, t', q', heq, hm⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨h, hm⟩
  · rintro ⟨h, hm⟩
    exact ⟨h, t, q, rfl, hm⟩

/-! ### The model -/

/-- **Internal Mauldin theorem.** For every `0 < s < 1` there are a countable transitive model
`N` and a subfield `F` of `ℝ` whose code set is in `N`, with `codeDimIn N F = s`. -/
theorem exists_ctm_subfield_codeDim {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (N : CTM.{u}) (F : Subfield ℝ), SetIn N.carrier (F : Set ℝ) ∧
      codeDimIn N.carrier (F : Set ℝ) = ENNReal.ofReal s := by
  classical
  -- Covering codes of `hullQ s` for the rational exponents above `s`.
  have hcov : ∀ b : {b : ℚ // s < b}, ∃ c : LineCode,
      HasExponent c (b.1 : ℝ) ∧ hullQ s ⊆ limsupSet cell1 c := by
    intro b
    have hb : (0 : ℝ) < b.1 := hs0.trans b.2
    exact code_of_dimH_lt_line _ _ hb
      ((dimH_hullQ_le hs0 hs1).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hb).mpr b.2))
  choose cb hcbexp hcbcov using hcov
  let E : Set ZFSet.{u} := Set.range fun b : {b : ℚ // s < b} => lineCodeZF.{u} (cb b)
  -- The hypotheses of the generic theorem.
  have hEc : E.Countable := Set.countable_range _
  have hEω : ∀ e ∈ E, e ⊆ ZFSet.omega := by
    rintro _ ⟨b, rfl⟩
    exact lineCodeZF_subset_omega _
  have hQc : ∀ q ∈ condsM.{u} s, Set.Countable {y : ZFSet.{u} | y ∈ q} := by
    intro q hq
    obtain ⟨K, hK, -, rfl⟩ := mem_condsM.mp hq
    exact codeSet_countable hK
  have hQω : ∀ q ∈ condsM.{u} s, ∀ y ∈ q, y ⊆ ZFSet.omega := by
    intro q hq y hy
    obtain ⟨K, -, -, rfl⟩ := mem_condsM.mp hq
    obtain ⟨x, -, rfl⟩ := mem_codeSet.mp hy
    exact realCode_subset_omega x
  have hbotc : ((⊥ : Subfield ℝ) : Set ℝ).Countable :=
    (Set.countable_range _).mono bot_subset_range
  have hq₀ : codeSet.{u} ((⊥ : Subfield ℝ) : Set ℝ) ∈ condsM.{u} s :=
    mem_condsM.mpr ⟨⊥, hbotc, fun x hx => Or.inr (bot_subset_range hx), rfl⟩
  have hq₀le : ∀ q ∈ condsM.{u} s, codeSet.{u} ((⊥ : Subfield ℝ) : Set ℝ) ⊆ q := by
    intro q hq
    obtain ⟨K, -, -, rfl⟩ := mem_condsM.mp hq
    exact codeSet_mono_iff.mpr fun x hx => (bot_le : (⊥ : Subfield ℝ) ≤ K) hx
  have hQchain : ∀ g : ℕ → ZFSet.{u}, (∀ n, g n ∈ condsM.{u} s) → (∀ n, g n ⊆ g (n + 1)) →
      ∃ q ∈ condsM.{u} s, ∀ n, g n ⊆ q := by
    intro g hg hmono
    have hK : ∀ n, ∃ K : Subfield ℝ, (K : Set ℝ).Countable ∧ (K : Set ℝ) ⊆ hullQ s ∧
        g n = codeSet (K : Set ℝ) := fun n => mem_condsM.mp (hg n)
    choose K hKc hKs hKg using hK
    have hKmono : Monotone K := monotone_nat_of_le_succ fun n => by
      have h := hmono n
      rw [hKg n, hKg (n + 1)] at h
      exact SetLike.coe_subset_coe.mp (codeSet_mono_iff.mp h)
    have hcoe : ((⨆ n, K n : Subfield ℝ) : Set ℝ) = ⋃ n, (K n : Set ℝ) :=
      Subfield.coe_iSup_of_directed hKmono.directed_le
    refine ⟨codeSet ((⨆ n, K n : Subfield ℝ) : Set ℝ), mem_condsM.mpr ⟨⨆ n, K n, ?_, ?_, rfl⟩,
      fun n => ?_⟩
    · rw [hcoe]
      exact Set.countable_iUnion hKc
    · rw [hcoe]
      exact Set.iUnion_subset hKs
    · rw [hKg n, codeSet_mono_iff, hcoe]
      exact Set.subset_iUnion (fun n => (K n : Set ℝ)) n
  have hTω : ∀ t, IsTaskM.{u} s t → t ⊆ ZFSet.omega := by
    rintro t ⟨c, b, rfl, -⟩
    exact lineCodeZF_subset_omega c
  have hD : ∀ t, IsTaskM.{u} s t → ∀ q ∈ condsM.{u} s,
      ∃ q' ∈ condsM.{u} s, q ⊆ q' ∧ ZFSet.pair t q' ∈ meetSetM.{u} s := by
    rintro t ⟨c₀, b, rfl, hb0, hbs, hc₀⟩ q hq
    obtain ⟨K, hKc, hKs, rfl⟩ := mem_condsM.mp hq
    have hdim : dimH (limsupSet cell1 c₀) < ENNReal.ofReal s :=
      (dimH_line_code_le c₀ b hb0 hc₀).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hs0).mpr hbs)
    obtain ⟨x, hxG, hsub⟩ := MauldinVendor.exists_extension hs0 hs1 K hKc hKs hdim
    let K' : Subfield ℝ := Subfield.closure ((K : Set ℝ) ∪ {x})
    have hK'c : (K' : Set ℝ).Countable :=
      MauldinVendor.countable_subfield_closure_of_countable (hKc.union (Set.countable_singleton x))
    have hK's : (K' : Set ℝ) ⊆ hullQ s := hsub
    have hKK' : (K : Set ℝ) ⊆ K' := fun y hy =>
      Subfield.subset_closure (s := (K : Set ℝ) ∪ {x}) (Set.mem_union_left _ hy)
    have hxK' : x ∈ (K' : Set ℝ) :=
      Subfield.subset_closure (s := (K : Set ℝ) ∪ {x}) (Set.mem_union_right _ (Set.mem_singleton x))
    have hq' : codeSet.{u} (K' : Set ℝ) ∈ condsM.{u} s := mem_condsM.mpr ⟨K', hK'c, hK's, rfl⟩
    refine ⟨codeSet (K' : Set ℝ), hq', codeSet_mono_iff.mpr hKK', ?_⟩
    refine pair_mem_meetSetM.mpr ⟨⟨ZFSet.mem_powerset.mpr (lineCodeZF_subset_omega c₀), hq'⟩,
      x, realCode_mem_codeSet.mpr hxK', fun c hc => ?_⟩
    rw [← lineCodeZF_injective hc]
    exact hxG
  -- The model and the generic family.
  obtain ⟨N, G, hGQ, hq₀G, hGdir, ⟨R, hRN, hR⟩, htask, hE⟩ :=
    ForcingToolkit.CTM.Collapse.exists_ctm_generic_union (condsM.{u} s) (meetSetM.{u} s) E
      (IsTaskM.{u} s)
      (codeSet.{u} ((⊥ : Subfield ℝ) : Set ℝ)) hEc hEω hQc hQω hq₀ hq₀le hQchain hTω hD
  -- The subfield coded by `R`.
  have hGK : ∀ q : G, ∃ K : Subfield ℝ, (K : Set ℝ).Countable ∧ (K : Set ℝ) ⊆ hullQ s ∧
      q.1 = codeSet (K : Set ℝ) := fun q => mem_condsM.mp (hGQ q.1 q.2)
  choose K hKc hKs hKq using hGK
  have : Nonempty G := ⟨⟨_, hq₀G⟩⟩
  have hdir : Directed (· ≤ ·) K := by
    intro a b
    obtain ⟨q, hq, haq, hbq⟩ := hGdir a.1 a.2 b.1 b.2
    have h1 : q = codeSet.{u} ((K ⟨q, hq⟩ : Subfield ℝ) : Set ℝ) := hKq ⟨q, hq⟩
    have ha : codeSet.{u} ((K a : Subfield ℝ) : Set ℝ) ⊆
        codeSet.{u} ((K ⟨q, hq⟩ : Subfield ℝ) : Set ℝ) := by
      rw [← hKq a, ← h1]
      exact haq
    have hb : codeSet.{u} ((K b : Subfield ℝ) : Set ℝ) ⊆
        codeSet.{u} ((K ⟨q, hq⟩ : Subfield ℝ) : Set ℝ) := by
      rw [← hKq b, ← h1]
      exact hbq
    exact ⟨⟨q, hq⟩, SetLike.coe_subset_coe.mp (codeSet_mono_iff.mp ha),
      SetLike.coe_subset_coe.mp (codeSet_mono_iff.mp hb)⟩
  let F : Subfield ℝ := ⨆ q : G, K q
  have hcoe : (F : Set ℝ) = ⋃ q : G, (K q : Set ℝ) := Subfield.coe_iSup_of_directed hdir
  have hFR : (F : Set ℝ) = realsOf R := by
    rw [hcoe]
    ext x
    rw [Set.mem_iUnion]
    change (∃ q : G, x ∈ (K q : Set ℝ)) ↔ realCode.{u} x ∈ R
    rw [hR]
    constructor
    · rintro ⟨q, hxq⟩
      refine ⟨q.1, q.2, ?_⟩
      rw [hKq q]
      exact realCode_mem_codeSet.mpr hxq
    · rintro ⟨q, hq, hxq⟩
      have h1 : q = codeSet.{u} ((K ⟨q, hq⟩ : Subfield ℝ) : Set ℝ) := hKq ⟨q, hq⟩
      rw [h1] at hxq
      exact ⟨⟨q, hq⟩, realCode_mem_codeSet.mp hxq⟩
  have hRcodes : ∀ z ∈ R, IsRealCode z := by
    intro z hz
    obtain ⟨q, hq, hzq⟩ := (hR z).mp hz
    obtain ⟨K', -, -, rfl⟩ := mem_condsM.mp (hGQ q hq)
    obtain ⟨x, -, rfl⟩ := mem_codeSet.mp hzq
    exact ⟨x, rfl⟩
  have hFH : (F : Set ℝ) ⊆ hullQ s := by
    rw [hcoe]
    exact Set.iUnion_subset hKs
  -- Upper bound: the covering codes of exponent `b > s` are in `N`.
  have hupper : ∀ b : ℚ, s < b → codeDimIn N.carrier (F : Set ℝ) ≤ ENNReal.ofReal b := by
    intro b hb
    have hb0 : (0 : ℚ) < b := by exact_mod_cast hs0.trans hb
    have hcN : LineCodeIn N.carrier (cb ⟨b, hb⟩) := hE (lineCodeZF.{u} (cb ⟨b, hb⟩)) ⟨⟨b, hb⟩, rfl⟩
    exact codeDim_le_of_code hb0 hcN (hcbexp ⟨b, hb⟩) (hFH.trans (hcbcov ⟨b, hb⟩))
  -- Lower bound: no code in `N` of exponent `b < s` covers `F`.
  have hlower : ∀ b : ℚ, 0 < b → ∀ c : LineCode, LineCodeIn N.carrier c →
      HasExponent c (b : ℝ) → (F : Set ℝ) ⊆ limsupSet cell1 c → s ≤ b := by
    intro b hb c hcN hcb hFc
    by_contra hlt
    have hbs : (b : ℝ) < s := not_le.mp hlt
    have ht : IsTaskM.{u} s (lineCodeZF.{u} c) := ⟨c, b, rfl, by exact_mod_cast hb.le, hbs, hcb⟩
    obtain ⟨q, hq, hpair⟩ := htask _ ht hcN
    obtain ⟨-, x, hxq, hx⟩ := pair_mem_meetSetM.mp hpair
    have hxF : x ∈ (F : Set ℝ) := by
      rw [hFR]
      exact (hR _).mpr ⟨q, hq, hxq⟩
    exact hx c rfl (hFc hxF)
  refine ⟨N, F, ?_, ?_⟩
  · show codeSet.{u} (F : Set ℝ) ∈ N.carrier
    rw [hFR, codeSet_realsOf hRcodes]
    exact hRN
  · apply le_antisymm
    · by_contra hlt
      have hlt' := not_le.mp hlt
      obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt'
      have hsq : s < (q : ℝ) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0.le).mp hq1
      exact absurd (hupper q hsq) (not_le.mpr hq2)
    · unfold codeDimIn codeDim
      refine le_iInf fun b => le_iInf fun hb => le_iInf fun hc => ?_
      obtain ⟨c, hcN, hcb, hFc⟩ := hc
      exact ENNReal.ofReal_le_ofReal (hlower b hb c hcN hcb hFc)

/-- The same for subrings. -/
theorem exists_ctm_subring_codeDim {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (N : CTM.{u}) (R : Subring ℝ), SetIn N.carrier (R : Set ℝ) ∧
      codeDimIn N.carrier (R : Set ℝ) = ENNReal.ofReal s := by
  obtain ⟨N, F, hF, hdim⟩ := exists_ctm_subfield_codeDim.{u} hs0 hs1
  exact ⟨N, F.toSubring, hF, hdim⟩

/-- **The #1154 dichotomy fails in some countable transitive model.** -/
theorem exists_ctm_not_dichotomyIn : ∃ N : CTM.{u}, ¬ DichotomyIn N.carrier := by
  obtain ⟨N, F, hF, hdim⟩ :=
    exists_ctm_subfield_codeDim.{u} (s := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨N, fun h => ?_⟩
  have hhalf : ENNReal.toReal (ENNReal.ofReal (1 / 2 : ℝ)) = 1 / 2 :=
    ENNReal.toReal_ofReal (by norm_num)
  rcases h.2 F hF with h0 | h1
  · have h' := congrArg ENNReal.toReal (hdim.symm.trans h0)
    rw [hhalf] at h'
    norm_num at h'
  · have h' := congrArg ENNReal.toReal (hdim.symm.trans h1)
    rw [hhalf] at h'
    norm_num at h'

/-- The same, in the `ZFSet` form of the dichotomy. -/
theorem exists_ctm_not_dichotomyInZF : ∃ N : CTM.{u}, ¬ DichotomyInZF N.carrier := by
  obtain ⟨N, hN⟩ := exists_ctm_not_dichotomyIn.{u}
  exact ⟨N, fun h => hN ((dichotomyInZF_iff N.carrier).mp h)⟩

/-- **The `model_not` half of an independence bundle.** Any sentence which, in every countable
transitive model, implies the dichotomy computed in that model fails in some countable transitive
model. -/
theorem exists_ctm_not_satisfies {φ : ZFFormula}
    (hφ : ∀ N : CTM.{u}, Satisfies N.carrier φ → DichotomyIn N.carrier) :
    ∃ N : CTM.{u}, ¬ Satisfies N.carrier φ := by
  obtain ⟨N, hN⟩ := exists_ctm_not_dichotomyIn.{u}
  exact ⟨N, fun h => hN (hφ N h)⟩

end E1154.CTM.Mauldin
