import Mathlib
import TopologyByExample.Forcing.Internal.Selector
import E1154.CTM.FinalDim
import E1154.CTM.AssemblyUnion
import E1154.CTM.AssemblyTail

/-!
# Lemma `reflect` from the reflection of functions to a stage (WP3, S17)

`reflect_of_stages`: let `N` be a transitive model and `N_θ ⊆ N` transitive models (the stages).
Suppose every function `f ∈ N` from subsets of `ω` to pairs of subsets of `ω`, and every
`B ⊆ ω` in `N`, reflect to a stage: `B ∈ N_θ` and `f ↾ P(ω)^{N_θ} ∈ N_θ`. WP2's
`reflect_stage` is exactly this, for the paper's iteration. Then the stages satisfy
`StagesIn.Reflect` (`AssemblyUnion`). `trap_of_trapAt` turns `TrapAt` for a coding of a stage
(`AssemblyTail`) into `StagesIn.Trap`.

The proof selects, inside `N` (topology-by-example's `exists_selector_of_definable`), for each
`x ⊆ ω` a point of `Ys` that the plane code read from `x` misses, if there is one. The selected
function reflects, and the points it picks for the codes of the stage form the set `Y`.
The relation is definable over `N` through a uniform formula (`relT`; `UF.definable` turns
the formulas of `FinalSyntax` into `DefinablePred`).

## Search record (25 Dec 2026)

topology-by-example@`bc1c08a`: `Internal.Selector` (`exists_selector_of_definable`),
`DefinablePred.spec`/`of_iff`, `realize_reindex`, `interleave_even` (`Layer001`-`Layer003`),
`IsFunction`, `dom`, `ran`, `apply`, `restrict` and `ran_mem` (`Layer004`), `powersetIn`
(`Layer002`), all reused. There is no bridge from `PureFormula` to `DefinablePred` there, and
`UF.definable` is that bridge for our syntax. Our `FinalDim` gives the formulas. No match from
`gh search code --language lean` for "PureFormula DefinablePred".
-/

set_option linter.unusedSimpArgs false

universe u

namespace ForcingToolkit.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller UF ATm E1154.CTM E1154

/-! ## Uniform formulas are definable with parameters -/

/-- Every formula of `UF` is definable over a transitive model (no parameters needed). -/
theorem UF.definable {T : Set ZFSet.{u}} [TransitiveModel T] (φ : UF) :
    DefinablePred T (fun ρ => φ.eval T ρ) := by
  obtain ⟨ψ, hψ⟩ := (UF.pure.{u} φ).exists_formula
  refine ⟨ψ.reindex (fun i => 2 * i), fun _ => ∅, fun _ => TransitiveModel.empty_mem T,
    fun ρ hρ => ?_⟩
  rw [realize_reindex]
  have e : (interleave ρ (fun _ => (∅ : ZFSet.{u}))) ∘ (fun i => 2 * i) = ρ :=
    funext fun i => interleave_even _ _ i
  rw [e]
  exact (hψ T TransitiveModel.trans ρ hρ).symm

/-! ## Membership of plane triples -/

theorem en_plane (t : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) :
    en.{u} t = zfNat (Nat.pair t.1 (Nat.pair (Nat.pair t.2.1.1 t.2.1.2)
      (Nat.pair t.2.2.1 t.2.2.2))) := rfl

/-- `en (n, (a₁, b₁), (a₂, b₂)) ∈ x`; variables `w n a₁ b₁ a₂ b₂ x`. -/
def tm5T : UF :=
  bex 0 (and (eqF (.var 0) (.pair (.var 2) (.pair (.pair (.var 3) (.var 4))
    (.pair (.var 5) (.var 6)))) 1) (mem 0 7))

theorem tm5T_iff' {T : Set ZFSet.{u}} [TransitiveModel T] (σ : ℕ → ZFSet.{u})
    (hw : σ 0 = ZFSet.omega) (h1 : σ 1 ∈ ZFSet.omega) (h2 : σ 2 ∈ ZFSet.omega)
    (h3 : σ 3 ∈ ZFSet.omega) (h4 : σ 4 ∈ ZFSet.omega) (h5 : σ 5 ∈ ZFSet.omega) :
    tm5T.eval T σ ↔
      en (natOf (σ 1), (natOf (σ 2), natOf (σ 3)), (natOf (σ 4), natOf (σ 5))) ∈ σ 6 := by
  simp only [tm5T, UF.eval_and, UF.eval_mem]
  rw [bexN_iff _ _ _ hw]
  have hv : ∀ n : ℕ, AllNat (envCons (zfNat.{u} n) σ)
      ((ATm.var 0).vs ++ (ATm.pair (.var 2) (.pair (.pair (.var 3) (.var 4))
        (.pair (.var 5) (.var 6)))).vs) := fun n => by
    simp [ATm.vs, zfNat_mem_omega, h1, h2, h3, h4, h5]
  constructor
  · rintro ⟨n, hn, hmem⟩
    rw [eqF_iff' _ _ _ _ (by simpa using hw) (hv n)] at hn
    simp only [ATm.ev, envCons_zero, envCons_succ, natOf_zfNat] at hn
    rw [en_plane]
    simpa [hn] using hmem
  · intro h
    refine ⟨Nat.pair (natOf (σ 1)) (Nat.pair (Nat.pair (natOf (σ 2)) (natOf (σ 3)))
      (Nat.pair (natOf (σ 4)) (natOf (σ 5)))), ?_, h⟩
    rw [eqF_iff' _ _ _ _ (by simpa using hw) (hv _)]
    simp [ATm.ev]

/-- Unfold formulas over numerals and triples, with plane triples. -/
syntax "ul_simp" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| ul_simp $[$loc]?) => `(tactic| simp (disch := (refine id ?_; simp [*,
      zfNat_mem_omega, allNat_cons, List.getD_cons_zero, List.getD_cons_succ, DTm.vs, ATm.vs, tv,
      p2, two])) only [UF.eval_mem,
      UF.eval_eq, UF.eval_not, UF.eval_and, UF.eval_or, UF.eval_imp, UF.eval_iff, UF.eval_at,
      UF.eval_bex, UF.eval_ball, UF.eval_ex, UF.eval_all,
      List.getD_cons_zero, List.getD_cons_succ, envCons_zero, envCons_succ, env3_zero, env3_one,
      env3_two, env3_add_three, ex3_iff, all3_iff, exN_iff, allN_iff, tmT_iff', tm5T_iff',
      dyLtD_iff, ltF_iff', eqF_iff', leF_iff', ATm.ev, p2, two, natOf_zfNat, tv_ev,
      Prod.mk.eta, zfNat_mem_omega, Nat.reduceAdd, Nat.zero_add, DTm.ev_mk] $[$loc]?)

/-! ## Points in the limsup set of a plane code -/

/-- The point coded by `(u, v)` lies in the limsup set of the plane triples of `x`, read on
the codes (for any sets `x u v`). -/
def LimS (x u v : ZFSet.{u}) : Prop :=
  ∀ N : ℕ, ∃ n, N ≤ n ∧ ∃ a₁ b₁ a₂ b₂ : ℕ, en.{u} (n, (a₁, b₁), (a₂, b₂)) ∈ x ∧
    (∀ s, dy s < dy (a₁, b₁, n) → en s ∈ u) ∧ (∀ s, en s ∈ u → dy s < dy (a₁ + 1, b₁, n)) ∧
    (∀ s, dy s < dy (a₂, b₂, n) → en s ∈ v) ∧ (∀ s, en s ∈ v → dy s < dy (a₂ + 1, b₂, n))

/-- `LimS x u v`; variables `w x u v`. -/
def limT : UF :=
  allN 0 (exN 1 (and (leF (.var 1) (.var 0) 2) (exN 2 (exN 3 (exN 4 (exN 5
    (and (tm5T.at_ [6, 4, 3, 2, 1, 0, 7]) (and
      (all3 6 (imp (dyLtD (tv 0) (.var 6, .var 5, .var 7) 9) (tmT.at_ [9, 2, 1, 0, 11])))
      (and (all3 6 (imp (tmT.at_ [9, 2, 1, 0, 11]) (dyLtD (tv 0) (.succ (.var 6), .var 5, .var 7) 9)))
      (and (all3 6 (imp (dyLtD (tv 0) (.var 4, .var 3, .var 7) 9) (tmT.at_ [9, 2, 1, 0, 12])))
        (all3 6 (imp (tmT.at_ [9, 2, 1, 0, 12])
          (dyLtD (tv 0) (.succ (.var 4), .var 3, .var 7) 9)))))))))))))

theorem limT_iff {T : Set ZFSet.{u}} [TransitiveModel T] (ρ : ℕ → ZFSet.{u})
    (hw : ρ 0 = ZFSet.omega) : limT.eval T ρ ↔ LimS (ρ 1) (ρ 2) (ρ 3) := by
  simp only [limT]
  ul_simp
  rfl

theorem mem_limsupSet2_iff (c : PlaneCode) (p : ℝ × ℝ) :
    p ∈ limsupSet cell2 c ↔ ∀ N : ℕ, ∃ n, N ≤ n ∧ ∃ a₁ b₁ a₂ b₂ : ℕ,
      ((a₁ : ℤ) - b₁, (a₂ : ℤ) - b₂) ∈ c n ∧
      dy (a₁, b₁, n) ≤ p.1 ∧ p.1 ≤ dy (a₁ + 1, b₁, n) ∧
      dy (a₂, b₂, n) ≤ p.2 ∧ p.2 ≤ dy (a₂ + 1, b₂, n) := by
  unfold limsupSet cell2 cell1
  refine forall_congr' fun N => exists_congr fun n => and_congr Iff.rfl ?_
  constructor
  · rintro ⟨j, hj, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨j.1.toNat, (-j.1).toNat, j.2.toNat, (-j.2).toNat, ?_, ?_, ?_, ?_, ?_⟩
    · convert hj using 1
      ext <;> simp only <;> omega
    · rw [dy_int]
      convert h1 using 3
      omega
    · rw [dy_int_succ]
      convert h2 using 4
      omega
    · rw [dy_int]
      convert h3 using 3
      omega
    · rw [dy_int_succ]
      convert h4 using 4
      omega
  · rintro ⟨a₁, b₁, a₂, b₂, hj, h1, h2, h3, h4⟩
    exact ⟨_, hj, ⟨(dy_int a₁ b₁ n) ▸ h1, (dy_int_succ a₁ b₁ n) ▸ h2⟩,
      ⟨(dy_int a₂ b₂ n) ▸ h3, (dy_int_succ a₂ b₂ n) ▸ h4⟩⟩

theorem limS_iff (e : PlaneCode) (p : ℝ × ℝ) :
    LimS (st.{u} (planeGraph e)) (realCode.{u} p.1) (realCode.{u} p.2) ↔
      p ∈ limsupSet cell2 e := by
  unfold LimS
  rw [mem_limsupSet2_iff]
  simp only [en_mem_realCode, en_mem_st]
  refine forall_congr' fun N => exists_congr fun n => and_congr Iff.rfl ?_
  refine exists_congr fun a₁ => exists_congr fun b₁ => exists_congr fun a₂ =>
    exists_congr fun b₂ => ?_
  rw [← dy_le_iff_forall, ← le_dy_iff_forall, ← dy_le_iff_forall, ← le_dy_iff_forall]
  exact Iff.rfl

/-- The set `y` is a pair `(u, v)` of sets of the model with `LimS x u v`. -/
def InLimS (T : Set ZFSet.{u}) (x y : ZFSet.{u}) : Prop :=
  ∃ u ∈ T, ∃ v ∈ T, y = ZFSet.pair u v ∧ LimS x u v

/-- `InLimS T x y`; variables `w x y`. -/
def inLimT : UF :=
  ex (ex (and (isPair 1 0 4) (limT.at_ [2, 3, 1, 0])))

theorem inLimT_iff {T : Set ZFSet.{u}} [TransitiveModel T] (ρ : ℕ → ZFSet.{u})
    (hw : ρ 0 = ZFSet.omega) : inLimT.eval T ρ ↔ InLimS T (ρ 1) (ρ 2) := by
  simp only [inLimT, UF.eval_ex, UF.eval_and, UF.eval_isPair, UF.eval_at]
  unfold InLimS
  refine exists_congr fun u => and_congr_right fun _ => exists_congr fun v =>
    and_congr_right fun _ => and_congr (by simp) ?_
  rw [limT_iff _ (by simpa using hw)]
  simp

theorem inLimS_planeCode {T : Set ZFSet.{u}} [TransitiveModel T] (e : PlaneCode) {p : ℝ × ℝ}
    (hp : planeCode.{u} p ∈ T) :
    InLimS T (st.{u} (planeGraph e)) (planeCode.{u} p) ↔ p ∈ limsupSet cell2 e := by
  rw [← limS_iff]
  constructor
  · rintro ⟨u, -, v, -, h, hl⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h.symm
    exact hl
  · intro hl
    have ha : ({realCode.{u} p.1} : ZFSet.{u}) ∈ T :=
      TransitiveModel.trans hp (by simp [planeCode, ZFSet.pair])
    have hab : ({realCode.{u} p.1, realCode.{u} p.2} : ZFSet.{u}) ∈ T :=
      TransitiveModel.trans hp (by simp [planeCode, ZFSet.pair])
    exact ⟨_, TransitiveModel.trans ha (ZFSet.mem_singleton.mpr rfl), _,
      TransitiveModel.trans hab (by simp), rfl, hl⟩

/-! ## The relation of the selector -/

/-- `y ∈ Bc`, and `y` is missed by the code read from `x` if some member of `Bc` is. -/
def RelS (T : Set ZFSet.{u}) (Bc x y : ZFSet.{u}) : Prop :=
  y ∈ Bc ∧ ((∃ y' ∈ Bc, ¬ InLimS T x y') → ¬ InLimS T x y)

/-- `RelS T Bc x y`; variables `Bc w x y`. -/
def relT : UF :=
  and (mem 3 0) (imp (bex 0 (not (inLimT.at_ [2, 3, 0]))) (not (inLimT.at_ [1, 2, 3])))

theorem relT_iff {T : Set ZFSet.{u}} [TransitiveModel T] (ρ : ℕ → ZFSet.{u}) {Bc : ZFSet.{u}}
    (hB : ρ 0 = Bc) (hw : ρ 1 = ZFSet.omega) : relT.eval T ρ ↔ RelS T Bc (ρ 2) (ρ 3) := by
  simp only [relT, UF.eval_and, UF.eval_mem, UF.eval_imp, UF.eval_bex, UF.eval_not, UF.eval_at]
  rw [inLimT_iff _ (by simpa using hw)]
  unfold RelS
  subst hB
  refine and_congr Iff.rfl (imp_congr ?_ Iff.rfl)
  refine exists_congr fun y' => and_congr_right fun _ => ?_
  rw [inLimT_iff _ (by simpa using hw)]
  simp

theorem definable_relS {T : Set ZFSet.{u}} [TransitiveModel T] {Bc : ZFSet.{u}} (hB : Bc ∈ T) :
    Definable2 T (RelS T Bc) :=
  (((UF.definable (T := T) relT).spec hB).spec TransitiveModel.omega_mem).of_iff fun ρ _ => by
    rw [relT_iff _ (Bc := Bc) (by simp) (by simp)]
    simp

end ForcingToolkit.CTM

namespace E1154.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller ForcingToolkit.CTM E1154

/-- Stages `N_θ`, with the generic slaloms `S θ`, seen as `StagesIn`. -/
def stagesOf {M : View} {ι : Type*} (Nθ : ι → Set ZFSet.{u}) (S : ι → ℕ → Finset ℕ) :
    StagesIn M :=
  ⟨ι, fun θ => Set2In (Nθ θ), fun θ => LineCodeIn (Nθ θ), fun θ => PlaneCodeIn (Nθ θ), S⟩

theorem st_empty {α : Type} [Coded α] : st.{u} (∅ : Set α) = ∅ := by
  ext x
  simp [mem_st]

/-- **Lemma `reflect`** from the reflection of functions to a stage. -/
theorem reflect_of_stages {N : Set ZFSet.{u}} [TransitiveModel N] {M : View}
    (hM1 : ∀ c, M.code1 c ↔ LineCodeIn N c) (hM2 : ∀ e, M.code2 e ↔ PlaneCodeIn N e)
    (hMs : ∀ Y, M.sets2 Y ↔ Set2In N Y)
    {ι : Type*} (Nθ : ι → Set ZFSet.{u}) [∀ θ, TransitiveModel (Nθ θ)] (hsub : ∀ θ, Nθ θ ⊆ N)
    (S : ι → ℕ → Finset ℕ)
    (hrefl : ∀ f B : ZFSet.{u}, f ∈ N → IsFunction f → dom f ⊆ ZFSet.powerset ZFSet.omega →
      (∀ y ∈ ran f, ∃ a b, y = ZFSet.pair a b ∧ a ⊆ ZFSet.omega ∧ b ⊆ ZFSet.omega) →
      B ∈ N → B ⊆ ZFSet.omega →
      ∃ θ, B ∈ Nθ θ ∧ restrict f (TransitiveModel.powersetIn (Nθ θ) ZFSet.omega) ∈ Nθ θ) :
    (stagesOf (M := M) Nθ S).Reflect := by
  intro B hB d Ys hYs hnc
  rw [hM1] at hB
  rw [hMs] at hYs
  have hne : Ys.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    refine hnc (fun _ => ∅) ((hM2 _).mpr ?_) (fun n _ => ?_) (by simp [h])
    · show st (planeGraph fun _ => ∅) ∈ N
      have : planeGraph (fun _ => (∅ : Finset (ℤ × ℤ))) = ∅ := by
        ext t
        simp [planeGraph]
      rw [this, st_empty]
      exact TransitiveModel.empty_mem N
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  obtain ⟨p₀, hp₀⟩ := hne
  have hBcN : codeSet2.{u} Ys ∈ N := hYs
  have hω := TransitiveModel.omega_mem (M := N)
  have hIN : TransitiveModel.powersetIn N ZFSet.omega ∈ N := TransitiveModel.powersetIn_mem hω
  obtain ⟨F, hFN, hFfun, hFP⟩ := exists_selector_of_definable hIN hBcN (definable_relS hBcN)
    fun x _ => by
      by_cases h : ∃ y' ∈ codeSet2.{u} Ys, ¬ InLimS N x y'
      · obtain ⟨y', hy', hn⟩ := h
        exact ⟨y', hy', hy', fun _ => hn⟩
      · exact ⟨planeCode p₀, planeCode_mem_codeSet2.mpr hp₀, planeCode_mem_codeSet2.mpr hp₀,
          fun h' => absurd h' h⟩
  have hF : IsFunction F := isFunction_of_isFunc hFfun
  have hdomF : dom F = TransitiveModel.powersetIn N ZFSet.omega := dom_eq_of_isFunc hFfun
  have hranF : ∀ y ∈ ran F, y ∈ codeSet2.{u} Ys := fun y hy => by
    obtain ⟨a, ha⟩ := mem_ran.mp hy
    exact (ZFSet.pair_mem_prod.mp (hFfun.1 ha)).2
  obtain ⟨θ, hBθ, hrθ⟩ := hrefl F (st (lineGraph B)) hFN hF
    (by
      rw [hdomF]
      intro x hx
      exact ZFSet.mem_powerset.mpr ((TransitiveModel.mem_powersetIn hω).mp hx).2)
    (fun y hy => by
      obtain ⟨p, -, rfl⟩ := mem_codeSet2.mp (hranF y hy)
      exact ⟨_, _, rfl, realCode_subset_omega _, realCode_subset_omega _⟩)
    hB (st_subset _)
  set F' := restrict F (TransitiveModel.powersetIn (Nθ θ) ZFSet.omega) with hF'
  have hranF' : ∀ z ∈ ran F', z ∈ codeSet2.{u} Ys := fun z hz => by
    obtain ⟨a, ha⟩ := mem_ran.mp hz
    exact hranF z (mem_ran.mpr ⟨a, (mem_restrict.mp ha).1⟩)
  set Y : Set (ℝ × ℝ) := {p | planeCode.{u} p ∈ ran F'} with hYdef
  have hYcode : codeSet2.{u} Y = ran F' := by
    ext z
    rw [mem_codeSet2]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hz
      obtain ⟨p, -, rfl⟩ := mem_codeSet2.mp (hranF' z hz)
      exact ⟨p, hz, rfl⟩
  refine ⟨θ, hBθ, Y, ?_, fun p hp => planeCode_mem_codeSet2.mp (hranF' _ hp), ?_⟩
  · show codeSet2.{u} Y ∈ Nθ θ
    rw [hYcode]
    exact ran_mem hrθ
  · intro e he hed hcov
    have hωθ := TransitiveModel.omega_mem (M := Nθ θ)
    have hxθ : st.{u} (planeGraph e) ∈ TransitiveModel.powersetIn (Nθ θ) ZFSet.omega :=
      (TransitiveModel.mem_powersetIn hωθ).mpr ⟨he, st_subset _⟩
    have hxI : st.{u} (planeGraph e) ∈ TransitiveModel.powersetIn N ZFSet.omega :=
      (TransitiveModel.mem_powersetIn hω).mpr ⟨hsub θ he, st_subset _⟩
    obtain ⟨hyBc, himp⟩ := hFP _ hxI
    obtain ⟨p, hpYs, hpnot⟩ := Set.not_subset.mp (hnc e ((hM2 e).mpr (hsub θ he)) hed)
    have hnot := himp ⟨planeCode p, planeCode_mem_codeSet2.mpr hpYs, by
      rw [inLimS_planeCode e (TransitiveModel.trans hBcN (planeCode_mem_codeSet2.mpr hpYs))]
      exact hpnot⟩
    obtain ⟨q, hqYs, hq⟩ := mem_codeSet2.mp hyBc
    have hqY : q ∈ Y := by
      show planeCode q ∈ ran F'
      rw [← hq]
      exact mem_ran.mpr ⟨_, pair_mem_restrict.mpr ⟨pair_apply_mem hF (hdomF ▸ hxI), hxθ⟩⟩
    rw [hq, inLimS_planeCode e (TransitiveModel.trans hBcN (planeCode_mem_codeSet2.mpr hqYs))]
      at hnot
    exact hnot (hcov hqY)

/-! ## Proposition `tail` at a stage, from the coding of the stage -/

/-- `TrapAt` for a coding of the stage `θ` is `StagesIn.Trap θ`. -/
theorem trap_of_trapAt {M : View} (V : StagesIn M) (θ : V.ι) (K : Coding)
    (hK1 : ∀ c, K.lineCode c ↔ V.code1 θ c) (hK2 : ∀ e, K.planeCode e ↔ V.code2 θ e)
    (hKp : ∀ Y, K.pairs Y ↔ V.pairs θ Y) (h : TrapAt K M.reals (V.slalom θ)) : V.Trap θ := by
  intro Y hY C hC hYC t ht ht1 hdim B hB hBt x hx hxc
  refine h Y ((hKp Y).mpr hY) C hC hYC t ht ht1 ?_ B ((hK1 B).mpr hB) hBt x hx hxc
  obtain ⟨d, hd, hnc⟩ := hdim
  exact ⟨d, hd, fun e he => hnc e ((hK2 e).mp he)⟩

end E1154.CTM
