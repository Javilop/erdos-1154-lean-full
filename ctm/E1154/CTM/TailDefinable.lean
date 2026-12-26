import E1154.CTM.TailRound
import TopologyByExample.Forcing.CohenSymmetry.Finite
import TopologyByExample.Forcing.Proper.LaverDecision
import TopologyByExample.Forcing.TreeIteration.LocalUniform
import TopologyByExample.Forcing.Layer015
import TopologyByExample.Forcing.Examples.CardinalInjectionHelpers
import TopologyByExample.Forcing.Internal.HTheta

/-!
# Definability of the round readings (WP2, for `TailGeneric`)

WP3's fusion `treeIter_fusion_rounds` builds its sequence by internal dependent choice, so the
round requirement must be definable over `M`. This file shows that the predicates of
`TailRound.lean` are:

* `uniform_pure`: a bounded statement about the generic extension by an initial segment `P_ξ`,
  holding at every generic through a condition `c ∈ P_ξ`, is a forcing statement of the ambient
  poset `P_β` at `c`, by one formula for all `ξ`;
* `ThroughSet M hβ`: the triples `(r, ξ, t)` with `ThroughC`, a ground set (`throughSet_mem`);
* `definable_bitsRead`, `definable_treeRead`, `definable_activated`.

Search record (26 Dec 2026): topology-by-example `FinTree/LocalUniform.lean` (`uniform_formula`,
`name_lift`) is the template of `uniform_pure`, for the one test of the fusion order;
`Layer015.forces_iff_forall_generic`, `Layer013.truth_lemma`, `Layer011.definable_forces`,
`Layer009.val_gDot`, `Layer008.definable1_isFiniteIn`, `CohenSymmetry.finite_in` and
`Proper.LaverDecision.IsFiniteIn.finite` are used as they are. No bounded formula for `apply`
nor for "some pair of the relation" was found as a `PureDelta0` lemma; `pure_exPair` and
`isApplyD_pure` below fill that gap.
-/

universe u

namespace E1154.CTM.Iterand

noncomputable section

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel FilterMiller

/-! ### Forcing over an initial segment inside the ambient poset -/

section Uniform

variable {M : CTM.{u}} {κ : ZFSet.{u}} (spec : CSIterSpec M κ)

/-- A statement holds at every `P_ξ`-generic through `c` iff it holds at the trace on `P_ξ` of
every `P_β`-generic through `c`. -/
theorem forall_generic_restrict_iff {ξ β : ZFSet.{u}} (hξ : ξ ∈ insert κ κ)
    (hβ : β ∈ insert κ κ) (hsub : ξ ⊆ β) (φ : ZFFormula) {c : ZFSet.{u}}
    (hc : c ∈ (csIterPoset M spec hξ).P) {ρ : ℕ → ZFSet.{u}} (hρM : ∀ i, ρ i ∈ M.carrier)
    (hρN : ∀ i, IsName (csIterPoset M spec hξ).P (ρ i)) :
    (∀ H, IsGeneric (csIterPoset M spec hξ) H → c ∈ H →
        Realize (genericExtension M.carrier (csIterPoset M spec hξ).P H) φ (val H ∘ ρ)) ↔
      ∀ G, IsGeneric (csIterPoset M spec hβ) G → c ∈ G →
        Realize (genericExtension M.carrier (csIterPoset M spec hξ).P
          {p | p ∈ (csIterPoset M spec hξ).P ∧ p ∈ G}) φ
          (val {p | p ∈ (csIterPoset M spec hξ).P ∧ p ∈ G} ∘ ρ) := by
  let P := csIterPoset M spec hξ
  let R := csIterPoset M spec hβ
  have hPR : P.P ⊆ R.P := csIterP_mono spec (csIter_mem_M spec hξ) (csIter_mem_M spec hβ) hsub
  constructor
  · intro h G hG hg
    exact h _ (csIter_generic_restrict spec hξ hβ hsub hG) ⟨hc, hg⟩
  intro h H hH hh
  by_contra hf
  obtain ⟨a, ha, haf⟩ := (truth_lemma hH (.not φ) hρM hρN).mp ((realize_not _ _ _).mpr hf)
  obtain ⟨r, hr, hra, hrc⟩ := hH.directed ha hh
  obtain ⟨G, hG, hg⟩ := exists_generic M R (hPR (hH.subset hr))
  have hK := csIter_generic_restrict spec hξ hβ hsub hG
  have hk : r ∈ {p | p ∈ P.P ∧ p ∈ G} := ⟨hH.subset hr, hg⟩
  have hneg := (truth_lemma hK (.not φ) hρM hρN).mpr ⟨r, hk, haf.mono hra⟩
  exact (realize_not _ _ _).mp hneg (h G hG (hK.upward hk hc hrc).2)

/-- **Uniform forcing over initial segments.** A bounded statement about `P_ξ`-names holding at
every `P_ξ`-generic through `c ∈ P_ξ` is forced at `c` in `P_β` (`ξ ⊆ β`), by one formula. -/
theorem uniform_pure {Φ : (ℕ → ZFSet.{u}) → Prop} (hΦ : PureDelta0 Φ) :
    ∃ φ : ZFFormula, ∀ {ξ β : ZFSet.{u}} (hξ : ξ ∈ insert κ κ) (hβ : β ∈ insert κ κ), ξ ⊆ β →
      ∀ {c : ZFSet.{u}}, c ∈ (csIterPoset M spec hξ).P → ∀ {ρ : ℕ → ZFSet.{u}},
      (∀ i, ρ i ∈ M.carrier) → (∀ i, IsName (csIterPoset M spec hξ).P (ρ i)) →
      (Forces (csIterPoset M spec hβ) φ c ρ ↔
        ∀ G, IsGeneric (csIterPoset M spec hξ) G → c ∈ G → Φ (val G ∘ ρ)) := by
  obtain ⟨φ, -, hφ⟩ := hΦ.exists_formula
  refine ⟨φ, fun {ξ β} hξ hβ hsub {c} hc {ρ} hρM hρN ↦ ?_⟩
  let P := csIterPoset M spec hξ
  let R := csIterPoset M spec hβ
  have hPR : P.P ⊆ R.P := csIterP_mono spec (csIter_mem_M spec hξ) (csIter_mem_M spec hβ) hsub
  have hρR i := TopologyByExample.Forcing.TreeIterLocal.name_lift hPR (hρN i)
  have hPΦ (H) (hH : IsGeneric P H) :
      Realize (genericExtension M.carrier P.P H) φ (val H ∘ ρ) ↔ Φ (val H ∘ ρ) :=
    hφ _ (M.extend P hH).model.trans _ fun i ↦ ⟨ρ i, hρM i, hρN i, rfl⟩
  have hRΦ (G) (hG : IsGeneric R G) :
      Realize (genericExtension M.carrier R.P G) φ (val G ∘ ρ) ↔ Φ (val G ∘ ρ) :=
    hφ _ (M.extend R hG).model.trans _ fun i ↦ ⟨ρ i, hρM i, (hρR i).1, rfl⟩
  have he (G : Set ZFSet.{u}) : val {p | p ∈ P.P ∧ p ∈ G} ∘ ρ = val G ∘ ρ :=
    funext fun i ↦ (hρR i).2 G
  refine (forces_iff_forall_generic M (csIterPoset M spec hβ) φ (hPR hc) hρM
    fun i ↦ (hρR i).1).trans ⟨fun hall H hH hh ↦ ?_, fun hall G hG hg ↦ ?_⟩
  · exact (hPΦ H hH).mp ((forall_generic_restrict_iff spec hξ hβ hsub φ hc hρM hρN).mpr
      (fun G hG hg ↦ (hPΦ _ (csIter_generic_restrict spec hξ hβ hsub hG)).mpr
        (cast (congrArg Φ (he G).symm) ((hRΦ G hG).mp (hall G hG hg)))) H hH hh)
  · exact (hRΦ G hG).mpr (cast (congrArg Φ (he G))
      (hall _ (csIter_generic_restrict spec hξ hβ hsub hG) ⟨hc, hg⟩))

end Uniform

/-! ### Bounded formulas -/

section Pure

private def exPairMap : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => n + 4

/-- Some pair `(a, b)` of the relation `ρ k` satisfies `P`, a bounded statement. -/
theorem pure_exPair (k : ℕ) {P : (ℕ → ZFSet.{u}) → Prop} (hP : PureDelta0 P) :
    PureDelta0 (fun ρ ↦ ∃ a b, ZFSet.pair a b ∈ ρ k ∧ P (envCons b (envCons a ρ))) := by
  have h := PureDelta0.bex k (PureDelta0.bex 0 (PureDelta0.bex 0 (PureDelta0.bex 1 ((PureDelta0.isPair 1 0 3).and (PureDelta0.reindex hP exPairMap)))))
  have he (ρ : ℕ → ZFSet.{u}) (x v a b : ZFSet.{u}) :
      (envCons b (envCons a (envCons v (envCons x ρ))) ∘ exPairMap) = envCons b (envCons a ρ) := by
    funext i; rcases i with _ | _ | i <;> rfl
  refine h.of_iff fun ρ ↦ ⟨?_, ?_⟩
  · rintro ⟨x, hx, v, -, a, -, b, -, hxe, hp⟩
    have hx' : x = ZFSet.pair a b := hxe
    exact ⟨a, b, hx' ▸ hx, cast (congrArg P (he ρ x v a b)) hp⟩
  · rintro ⟨a, b, hab, hp⟩
    exact ⟨ZFSet.pair a b, hab, {a, b}, ZFSet.mem_pair.mpr (Or.inr rfl), a,
      ZFSet.mem_pair.mpr (Or.inl rfl), b, ZFSet.mem_pair.mpr (Or.inr rfl), rfl,
      cast (congrArg P (he ρ _ _ a b)).symm hp⟩

/-- `z = apply w k`, by bounded quantifiers. -/
def IsApplyD (w k z : ZFSet.{u}) : Prop :=
  (∀ y ∈ z, ∃ a b, ZFSet.pair a b ∈ w ∧ a = k ∧ y ∈ b) ∧
    ¬ ∃ a b, ZFSet.pair a b ∈ w ∧ a = k ∧ ¬ b ⊆ z

theorem isApplyD_pure (w k z : ℕ) :
    PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦ IsApplyD (ρ w) (ρ k) (ρ z)) :=
  ((PureDelta0.ball z (pure_exPair (w + 1) ((PureDelta0.eq 1 (k + 3)).and (PureDelta0.mem 2 0)))).and
    (pure_exPair w ((PureDelta0.eq 1 (k + 2)).and
      (PureDelta0.subset 0 (z + 2)).not)).not).of_iff fun _ ↦ Iff.rfl

theorem mem_apply_iff {w k y : ZFSet.{u}} : y ∈ apply w k ↔ ∃ b, ZFSet.pair k b ∈ w ∧ y ∈ b := by
  unfold apply
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨b, hb, hy⟩
    exact ⟨b, (ZFSet.mem_sep.mp hb).2, hy⟩
  · rintro ⟨b, hb, hy⟩
    exact ⟨b, ZFSet.mem_sep.mpr ⟨mem_ran.mpr ⟨k, hb⟩, hb⟩, hy⟩

theorem isApplyD_iff {w k z : ZFSet.{u}} : IsApplyD w k z ↔ z = apply w k := by
  constructor
  · rintro ⟨h1, h2⟩
    ext y
    rw [mem_apply_iff]
    constructor
    · intro hy
      obtain ⟨a, b, hab, rfl, hyb⟩ := h1 y hy
      exact ⟨b, hab, hyb⟩
    · rintro ⟨b, hb, hyb⟩
      by_contra hyz
      exact h2 ⟨k, b, hb, rfl, fun hsub ↦ hyz (hsub hyb)⟩
  · rintro rfl
    refine ⟨fun y hy ↦ ?_, ?_⟩
    · obtain ⟨b, hb, hyb⟩ := mem_apply_iff.mp hy
      exact ⟨k, b, hb, rfl, hyb⟩
    · rintro ⟨a, b, hab, rfl, hn⟩
      exact hn fun y hy ↦ mem_apply_iff.mpr ⟨b, hab, hy⟩

/-- `(k, apply w k) ∈ T`, by bounded quantifiers. -/
def PairApplyD (k w T : ZFSet.{u}) : Prop := ∃ a z, ZFSet.pair a z ∈ T ∧ a = k ∧ IsApplyD w k z

theorem pairApplyD_pure (k w T : ℕ) :
    PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦ PairApplyD (ρ k) (ρ w) (ρ T)) :=
  (pure_exPair T ((PureDelta0.eq 1 (k + 2)).and (isApplyD_pure (w + 2) (k + 2) 0))).of_iff
    fun _ ↦ Iff.rfl

theorem pairApplyD_iff {k w T : ZFSet.{u}} : PairApplyD k w T ↔ ZFSet.pair k (apply w k) ∈ T := by
  unfold PairApplyD
  simp only [isApplyD_iff]
  constructor
  · rintro ⟨a, z, h, rfl, rfl⟩
    exact h
  · intro h
    exact ⟨k, _, h, rfl, rfl⟩

/-- The branch condition `OnBranch`, with the generic filter as a set `Gs` and the ground set of
`ThroughC` triples as `T`. -/
def OBd (Gs F f T : ZFSet.{u}) : Prop :=
  ∀ ξ ∈ F, ∃ r ∈ Gs, ∃ a t, ZFSet.pair a t ∈ f ∧ a = ξ ∧
    ∃ r' y, ZFSet.pair r' y ∈ T ∧ r' = r ∧ y = ZFSet.pair ξ t

theorem oBd_pure (g F f T : ℕ) :
    PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦ OBd (ρ g) (ρ F) (ρ f) (ρ T)) :=
  (PureDelta0.ball F (PureDelta0.bex (g + 1) (pure_exPair (f + 2) ((PureDelta0.eq 1 3).and (pure_exPair (T + 4)
    ((PureDelta0.eq 1 4).and (PureDelta0.isPair 5 2 0))))))).of_iff fun _ ↦ Iff.rfl

theorem oBd_iff {Gs F f T : ZFSet.{u}} (hf : IsFunction f) (hF : F ⊆ dom f) :
    OBd Gs F f T ↔ ∀ ξ ∈ F, ∃ r ∈ Gs, ZFSet.pair r (ZFSet.pair ξ (apply f ξ)) ∈ T := by
  refine forall₂_congr fun ξ hξ ↦ exists_congr fun r ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨a, t, hat, rfl, r', y, hy, rfl, rfl⟩
    rwa [apply_eq_of_mem hf hat]
  · intro h
    exact ⟨ξ, _, pair_apply_mem hf (hF hξ), rfl, r, _, h, rfl, rfl⟩

/-- Every node of the tree `x` is comparable with `t` (`g` is `graph IsPre`). -/
def CmpAllD (x t g : ZFSet.{u}) : Prop := ∀ y ∈ x, ZFSet.pair y t ∈ g ∨ ZFSet.pair t y ∈ g

theorem cmpAllD_pure : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦ CmpAllD (ρ 0) (ρ 1) (ρ 2)) :=
  (PureDelta0.ball 0 ((PureDelta0.pair_mem 0 2 3).or (PureDelta0.pair_mem 2 0 3))).of_iff fun _ ↦ Iff.rfl

/-- `StemNormOn` with the graphs and constants as variables: `x, L, LongGe, IsFst, NorGe, IsKid,
ω, en 4` at `0, …, 7`. -/
def StemNormD (x L LG Fs Nr Kd w four : ZFSet.{u}) : Prop :=
  (∀ y ∈ x, ∀ y' ∈ x, (∀ j ∈ w, L ∈ j → ZFSet.pair j y ∉ LG) →
      (∀ j ∈ w, L ∈ j → ZFSet.pair j y' ∉ LG) →
      (∀ j ∈ w, ZFSet.pair j y ∈ LG ↔ ZFSet.pair j y' ∈ LG) → y = y') ∧
    NormGeOn w LG Fs Nr Kd x four L

theorem stemNormD_pure : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦
    StemNormD (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7)) :=
  ((PureDelta0.ball 0 (PureDelta0.ball 1
    ((PureDelta0.ball 8 ((PureDelta0.mem 4 0).imp (PureDelta0.pair_mem 0 2 5).not)).imp
    ((PureDelta0.ball 8 ((PureDelta0.mem 4 0).imp (PureDelta0.pair_mem 0 1 5).not)).imp
    ((PureDelta0.ball 8 ((PureDelta0.pair_mem 0 2 5).iff (PureDelta0.pair_mem 0 1 5))).imp
      (PureDelta0.eq 1 0)))))).and
    (normGeOn_pure 6 2 3 4 5 0 7 1)).of_iff fun _ ↦ Iff.rfl

/-- Every key of the relation `tab` is a function from `F` to `Full`. -/
def TabFunsD (tab F Full : ZFSet.{u}) : Prop :=
  ¬ ∃ f w, ZFSet.pair f w ∈ tab ∧ ¬ ZFSet.IsFunc F Full f

theorem tabFunsD_pure (tab F Full : ℕ) :
    PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦ TabFunsD (ρ tab) (ρ F) (ρ Full)) :=
  (pure_exPair tab (PureDelta0.isFunc (F + 2) (Full + 2) 1).not).not.of_iff fun _ ↦ Iff.rfl

theorem tabFunsD_iff {tab F Full : ZFSet.{u}} :
    TabFunsD tab F Full ↔ ∀ f ∈ dom tab, ZFSet.IsFunc F Full f := by
  unfold TabFunsD
  constructor
  · intro h f hf
    obtain ⟨w, hw⟩ := mem_dom.mp hf
    by_contra hn
    exact h ⟨f, w, hw, hn⟩
  · rintro h ⟨f, w, hw, hn⟩
    exact hn (h f (mem_dom.mpr ⟨w, hw⟩))

/-- The body of `BitsRead`: `Gs, τ, tab, F, n, T`. -/
def BitsBodyD (Gs τv tab F n T : ZFSet.{u}) : Prop :=
  (∃ f w, ZFSet.pair f w ∈ tab ∧ OBd Gs F f T) ∧
    ¬ ∃ f w, ZFSet.pair f w ∈ tab ∧ OBd Gs F f T ∧ ¬ ∀ k ∈ n, PairApplyD k w τv

theorem bitsBodyD_pure : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦
    BitsBodyD (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) :=
  ((pure_exPair 2 (oBd_pure 2 5 1 7)).and (pure_exPair 2 ((oBd_pure 2 5 1 7).and
    (PureDelta0.ball 6 (pairApplyD_pure 0 1 4)).not)).not).of_iff fun _ ↦ Iff.rfl

/-- The body of `TreeRead`: `Gs, σ, tab, F, T, Full, LongGe, h + 1`. -/
def TreeBodyD (Gs σv tab F T Full LG sh : ZFSet.{u}) : Prop :=
  (∃ f x, ZFSet.pair f x ∈ tab ∧ OBd Gs F f T) ∧
    ¬ ∃ f x, ZFSet.pair f x ∈ tab ∧ OBd Gs F f T ∧
      ¬ ∀ y ∈ Full, ZFSet.pair sh y ∉ LG → (y ∈ σv ↔ y ∈ x)

theorem treeBodyD_pure : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦
    TreeBodyD (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7)) :=
  ((pure_exPair 2 (oBd_pure 2 5 1 6)).and (pure_exPair 2 ((oBd_pure 2 5 1 6).and
    (PureDelta0.ball 7 ((PureDelta0.pair_mem 10 0 9).not.imp ((PureDelta0.mem 0 4).iff
      (PureDelta0.mem 0 1)))).not)).not).of_iff fun _ ↦ Iff.rfl

end Pure

/-! ### Tables, read through pairs -/

/-- Reading a function on its pairs. -/
theorem table_iff {tab : ZFSet.{u}} (ht : IsFunction tab) (P : ZFSet.{u} → Prop)
    (V : ZFSet.{u} → ZFSet.{u} → Prop) :
    ((∃ f ∈ dom tab, P f) ∧ ∀ f ∈ dom tab, P f → V f (apply tab f)) ↔
      ((∃ f w, ZFSet.pair f w ∈ tab ∧ P f) ∧ ¬ ∃ f w, ZFSet.pair f w ∈ tab ∧ P f ∧ ¬ V f w) := by
  constructor
  · rintro ⟨⟨f, hf, hp⟩, h⟩
    obtain ⟨w, hw⟩ := mem_dom.mp hf
    refine ⟨⟨f, w, hw, hp⟩, ?_⟩
    rintro ⟨f', w', hw', hp', hn⟩
    have := h f' (mem_dom.mpr ⟨w', hw'⟩) hp'
    rw [apply_eq_of_mem ht hw'] at this
    exact hn this
  · rintro ⟨⟨f, w, hw, hp⟩, h⟩
    refine ⟨⟨f, mem_dom.mpr ⟨w, hw⟩, hp⟩, fun f' hf' hp' ↦ ?_⟩
    by_contra hn
    exact h ⟨f', _, pair_apply_mem ht hf', hp', hn⟩

/-! ### Coordinates -/

section Coord

variable (M : CTM.{u}) {β : ZFSet.{u}}
  (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

/-- The data at a coordinate of a condition: the restriction is a condition of `P_ξ`, and the
entry is a `P_ξ`-name in `M`. -/
theorem coord_data {ξ r : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier)
    (hr : r ∈ (csIterPoset M (iterSpec M) hβ).P) (hd : ξ ∈ dom r) :
    restrict r ξ ∈ (PreP M hξ).P ∧ apply r ξ ∈ M.carrier ∧ IsName (PreP M hξ).P (apply r ξ) ∧
      ξ ⊆ β ∧ ξ ∈ β := by
  have ha := (mem_csIterP (iterSpec M) hβ).mp hr
  have hξβ : ξ ∈ β := ha.2.2.1 hd
  obtain ⟨hb, -⟩ := ha.2.2.2.2 ξ hξβ hd
  exact ⟨(csIter_le_restrict (iterSpec M) (ZFSet.mem_insert_of_mem _ hξ) hβ
      (ForcingPoset.Le.refl hr)).mem_left,
    M.model.trans (csIterStageQ M (iterSpec M) hξ).B_mem hb,
    (csIterStageQ M (iterSpec M) hξ).B_names _ hb,
    (csIter_isOrdinal (iterSpec M) hβ).isTransitive ξ hξβ, hξβ⟩

/-- A coordinate of the domain of a condition of `P_β` lies below `ℵ₂`. -/
theorem coord_lt {ξ r : ZFSet.{u}} (hr : r ∈ (csIterPoset M (iterSpec M) hβ).P)
    (hd : ξ ∈ dom r) : ξ ∈ aleph2In M.carrier :=
  csIter_subset_kappa (iterSpec M) hβ (((mem_csIterP (iterSpec M) hβ).mp hr).2.2.1 hd)

/-- The ground set of triples `(r, ξ, t)` with `ThroughC`. -/
def ThroughSet : ZFSet.{u} :=
  ZFSet.sep (fun x ↦ ∃ r ξ t, x = ZFSet.pair r (ZFSet.pair ξ t) ∧
      ∃ hξ : ξ ∈ aleph2In M.carrier, ThroughC M hξ r t)
    ((csIterPoset M (iterSpec M) hβ).P.prod (β.prod ZFSet.omega))

theorem pair_mem_throughSet {r ξ t : ZFSet.{u}} :
    ZFSet.pair r (ZFSet.pair ξ t) ∈ ThroughSet M hβ ↔
      (r ∈ (csIterPoset M (iterSpec M) hβ).P ∧ ξ ∈ β ∧ t ∈ ZFSet.omega.{u}) ∧
        ∃ hξ : ξ ∈ aleph2In M.carrier, ThroughC M hξ r t := by
  unfold ThroughSet
  rw [ZFSet.mem_sep, ZFSet.pair_mem_prod, ZFSet.pair_mem_prod]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨r, ξ, t, rfl, h⟩⟩
  rintro ⟨r', ξ', t', he, h⟩
  obtain ⟨rfl, he'⟩ := ZFSet.pair_inj.mp he
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he'
  exact h

/-- The parameters of the `ThroughC` test. -/
def thEnv (σ t : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => σ
  | 1 => check ∅ t
  | _ => check ∅ (graph IsPre)

/-- The `ThroughC` formula. -/
noncomputable def thFormula : ZFFormula :=
  (uniform_pure (M := M) (iterSpec M) cmpAllD_pure).choose

theorem check_data {ξ x : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier) (hx : x ∈ M.carrier) :
    check ∅ x ∈ M.carrier ∧ IsName (PreP M hξ).P (check ∅ x) :=
  ⟨check_mem (PreP M hξ).one_mem hx, isName_check (PreP M hξ).one_mem_P x⟩

theorem throughC_iff_forces {ξ r t : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier)
    (hr : r ∈ (csIterPoset M (iterSpec M) hβ).P) (hd : ξ ∈ dom r) (ht : t ∈ M.carrier) :
    ThroughC M hξ r t ↔
      Forces (csIterPoset M (iterSpec M) hβ) (thFormula M) (restrict r ξ) (thEnv (apply r ξ) t) := by
  obtain ⟨hc, hσM, hσN, hsub, -⟩ := coord_data M hβ hξ hr hd
  have hG : (graph IsPre : ZFSet.{u}) ∈ M.carrier := iPar_mem 5
  have hρ (i : ℕ) : thEnv (apply r ξ) t i ∈ M.carrier ∧
      IsName (PreP M hξ).P (thEnv (apply r ξ) t i) := by
    rcases i with _ | _ | i
    exacts [⟨hσM, hσN⟩, check_data M hξ ht, check_data M hξ hG]
  refine Iff.trans ?_ ((uniform_pure (M := M) (iterSpec M) cmpAllD_pure).choose_spec
    (ZFSet.mem_insert_of_mem _ hξ) hβ hsub hc (fun i ↦ (hρ i).1) (fun i ↦ (hρ i).2)).symm
  unfold ThroughC
  refine ⟨fun ⟨_, h⟩ G hG hg ↦ ?_, fun h ↦ ⟨hd, fun G hG hg ↦ ?_⟩⟩
  · have h0 : (∅ : ZFSet.{u}) ∈ G := hG.one_mem
    show CmpAllD (val G (apply r ξ)) (val G (check ∅ t)) (val G (check ∅ (graph IsPre)))
    rw [val_check h0, val_check h0]
    exact h G hG hg
  · have h0 : (∅ : ZFSet.{u}) ∈ G := hG.one_mem
    have := h G hG hg
    change CmpAllD (val G (apply r ξ)) (val G (check ∅ t)) (val G (check ∅ (graph IsPre)))
      at this
    rw [val_check h0, val_check h0] at this
    exact this

/-- `OnBranch` through the ground set of triples. -/
theorem onBranch_iff_oBd {G : Set ZFSet.{u}} {Gs F f : ZFSet.{u}}
    (hGs : ∀ x, x ∈ Gs ↔ x ∈ G) (hGP : G ⊆ (csIterPoset M (iterSpec M) hβ).P)
    (hf : ZFSet.IsFunc F (st pNorm.Full : ZFSet.{u}) f) :
    OnBranch M G F f ↔ OBd Gs F f (ThroughSet M hβ) := by
  have hfun := isFunction_of_isFunc hf
  have hFd : F ⊆ dom f := fun ξ hξ ↦ by
    obtain ⟨w, hw, -⟩ := hf.2 ξ hξ
    exact mem_dom.mpr ⟨w, hw⟩
  rw [oBd_iff hfun hFd]
  refine forall₂_congr fun ξ hξ ↦ ⟨?_, ?_⟩
  · rintro ⟨hξ', r, hrG, hth⟩
    have hr := hGP hrG
    have happ : apply f ξ ∈ ZFSet.omega.{u} :=
      st_subset _ (ZFSet.pair_mem_prod.mp (hf.1 (pair_apply_mem hfun (hFd hξ)))).2
    exact ⟨r, (hGs r).mpr hrG, (pair_mem_throughSet M hβ).mpr
      ⟨⟨hr, ((mem_csIterP (iterSpec M) hβ).mp hr).2.2.1 hth.1, happ⟩, hξ', hth⟩⟩
  · rintro ⟨r, hrG, hmem⟩
    obtain ⟨-, hξ', hth⟩ := (pair_mem_throughSet M hβ).mp hmem
    exact ⟨hξ', r, (hGs r).mp hrG, hth⟩

/-- A branch condition at coordinates below `ξ` sees only the trace of the filter on `P_ξ`. -/
theorem onBranch_restrict {ξ : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier) (hsub : ξ ⊆ β)
    {G : Set ZFSet.{u}} (hG : IsGeneric (csIterPoset M (iterSpec M) hβ) G) {F f : ZFSet.{u}}
    (hF : F ⊆ ξ) :
    OnBranch M {p | p ∈ (PreP M hξ).P ∧ p ∈ G} F f ↔ OnBranch M G F f := by
  refine forall₂_congr fun η hη ↦ exists_congr fun hη' ↦ ⟨?_, ?_⟩
  · rintro ⟨r, ⟨-, hrG⟩, hth⟩
    exact ⟨r, hrG, hth⟩
  · rintro ⟨r, hrG, hd, hth⟩
    have hr := hG.subset hrG
    have hηξ : η ∈ ξ := hF hη
    have hfun := ((mem_csIterP (iterSpec M) hβ).mp hr).2.1
    have hle := csIter_le_restrict_self (iterSpec M) (ZFSet.mem_insert_of_mem _ hξ) hβ hsub hr
    have hres := (csIter_le_restrict (iterSpec M) (ZFSet.mem_insert_of_mem _ hξ) hβ
      (ForcingPoset.Le.refl hr)).mem_left
    have hηs : η ⊆ ξ :=
      (csIter_isOrdinal (iterSpec M) (ZFSet.mem_insert_of_mem _ hξ)).isTransitive η hηξ
    refine ⟨restrict r ξ, ⟨hres, hG.upward hrG hle.mem_right hle⟩, ?_, ?_⟩
    · rw [dom_restrict]
      exact ZFSet.mem_inter.mpr ⟨hd, hηξ⟩
    · intro H hH hh
      rw [restrict_restrict_of_subset hηs] at hh
      rw [apply_restrict hfun hd hηξ]
      exact hth H hH hh

end Coord

/-! ### The readings as forcing statements -/

section Readings

variable (M : CTM.{u}) {β : ZFSet.{u}}
  (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

theorem name_data {γ : ZFSet.{u}} (hγ : γ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    {x : ZFSet.{u}} (hx : x ∈ M.carrier) :
    check ∅ x ∈ M.carrier ∧ IsName (csIterPoset M (iterSpec M) hγ).P (check ∅ x) :=
  ⟨check_mem (TransitiveModel.empty_mem M.carrier) hx,
    isName_check (csIterPoset M (iterSpec M) hγ).one_mem_P x⟩

/-- Closes an equality between two forcing statements whose arguments agree by unfolding. -/
local macro "env_eq" : tactic => `(tactic| (congr 1 <;> first
  | rfl
  | (funext i; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl)))

/-- Forcing with reindexed variables. -/
theorem definable_forces_map {N : Set ZFSet.{u}} [TransitiveModel N] (P : ForcingPoset N)
    (φ : ZFFormula) (g : ℕ → ℕ) :
    DefinablePred N (fun ρ ↦ Forces P φ (ρ (g 0)) (fun i ↦ ρ (g (i + 1)))) :=
  (definable_forces P φ).reindex g

/-! #### The ground set of triples -/

private def thMap : ℕ → ℕ
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | _ => 0

theorem throughSet_mem : ThroughSet M hβ ∈ M.carrier := by
  have ht := M.model.trans
  have hn := TransitiveModel.nonempty (M := M.carrier)
  have h0 := TransitiveModel.empty_mem M.carrier
  have hP := (csIterPoset M (iterSpec M) hβ).P_mem
  have hβM := csIter_mem_M (iterSpec M) hβ
  have hω : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have hG : (graph IsPre : ZFSet.{u}) ∈ M.carrier := iPar_mem 5
  have hcG := check_mem h0 hG
  have hck : DefinablePred M.carrier (fun ρ ↦ ρ 1 = check ∅ (ρ 0)) := definable2_check h0
  -- variables: `t, ξ, r, x` at `0, 1, 2, 3`
  have hB1 : DefinablePred M.carrier (fun ρ ↦ ∃ y ∈ M.carrier,
      y = ZFSet.pair (ρ 1) (ρ 0) ∧ ρ 3 = ZFSet.pair (ρ 2) y) :=
    DefinablePred.ex ((Delta0Pred.isPair ht hn 2 1 0).toDefinable.and
      (Delta0Pred.isPair ht hn 3 0 4).toDefinable)
  have hB3 : DefinablePred M.carrier (fun ρ ↦ ∃ c ∈ M.carrier, c = restrict (ρ 2) (ρ 1) ∧
      ∃ σ ∈ M.carrier, ZFSet.pair (ρ 1) σ ∈ ρ 2 ∧ ∃ ct ∈ M.carrier, ct = check ∅ (ρ 0) ∧
        Forces (csIterPoset M (iterSpec M) hβ) (thFormula M) c (thEnv σ (ρ 0))) := by
    have hF := (definable_forces_map (csIterPoset M (iterSpec M) hβ) (thFormula M) thMap).spec
      hcG
    have h := DefinablePred.ex ((Delta0Pred.isRestrict ht hn 3 2 0).toDefinable.and
      (DefinablePred.ex ((Delta0Pred.pair_mem ht hn 3 0 4).toDefinable.and
        (DefinablePred.ex ((hck.reindex fun | 0 => 3 | _ => 0).and hF)))))
    refine h.of_iff fun ρ _ ↦ exists_congr fun c ↦ and_congr_right fun _ ↦ and_congr_right
      fun _ ↦ exists_congr fun σ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨ct, hct, hct', hf⟩
      refine ⟨ct, hct, hct', ?_⟩
      have hct'' : ct = check ∅ (ρ 0) := hct'
      subst hct''
      exact cast (by env_eq) hf
    · rintro ⟨ct, hct, hct', hf⟩
      refine ⟨ct, hct, hct', ?_⟩
      have hct'' : ct = check ∅ (ρ 0) := hct'
      subst hct''
      exact cast (by env_eq) hf
  have hD := DefinablePred.bex_const ht hP (DefinablePred.bex_const ht hβM
    (DefinablePred.bex_const ht hω (hB1.and ((Delta0Pred.mem_dom ht hn 1 2).toDefinable.and hB3))))
  have hbase : (csIterPoset M (iterSpec M) hβ).P.prod (β.prod ZFSet.omega) ∈ M.carrier :=
    TransitiveModel.prod_mem hP (TransitiveModel.prod_mem hβM hω)
  have hsep := sep_mem_of_definable (M := M.carrier) (P := fun x ↦
    ∃ r ∈ (csIterPoset M (iterSpec M) hβ).P, ∃ ξ ∈ β, ∃ t ∈ ZFSet.omega.{u},
      (∃ y ∈ M.carrier, y = ZFSet.pair ξ t ∧ x = ZFSet.pair r y) ∧ ξ ∈ dom r ∧
      ∃ c ∈ M.carrier, c = restrict r ξ ∧ ∃ σ ∈ M.carrier, ZFSet.pair ξ σ ∈ r ∧
        ∃ ct ∈ M.carrier, ct = check ∅ t ∧
          Forces (csIterPoset M (iterSpec M) hβ) (thFormula M) c (thEnv σ t))
    (hD.of_iff fun _ _ ↦ Iff.rfl) hbase
  convert hsep using 1
  ext x
  unfold ThroughSet
  rw [ZFSet.mem_sep, ZFSet.mem_sep]
  refine and_congr_right fun hx ↦ ?_
  obtain ⟨r, hr, z, hz, rfl⟩ := ZFSet.mem_prod.mp hx
  obtain ⟨ξ, hξ, t, htω, rfl⟩ := ZFSet.mem_prod.mp hz
  have htM : t ∈ M.carrier := ht hω htω
  have hfun := ((mem_csIterP (iterSpec M) hβ).mp hr).2.1
  constructor
  · rintro ⟨r', ξ', t', he, hξ', hth⟩
    obtain ⟨rfl, he'⟩ := ZFSet.pair_inj.mp he
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he'
    have hd := hth.1
    refine ⟨_, hr, _, hξ, _, htω, ⟨_, TransitiveModel.pair_mem (ht hβM hξ) htM, rfl, rfl⟩,
      hd, _, restrict_mem (ht hP hr) (ht hβM hξ), rfl, _,
      apply_mem (ht hP hr) (ht hβM hξ), pair_apply_mem hfun hd, _, check_mem h0 htM, rfl,
      (throughC_iff_forces M hβ hξ' hr hd htM).mp hth⟩
  · rintro ⟨r', -, ξ', -, t', -, ⟨y, -, hy, he⟩, hd, c, -, hc, σ, -, hσ, ct, -, hct, hf⟩
    subst hy
    obtain ⟨rfl, he''⟩ := ZFSet.pair_inj.mp he
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he''
    have hσ' := apply_eq_of_mem hfun hσ
    subst hc hσ' hct
    have hξ2 := coord_lt M hβ hr hd
    exact ⟨_, _, _, rfl, hξ2, (throughC_iff_forces M hβ hξ2 hr hd htM).mpr hf⟩

/-! #### Tables -/

theorem isTable_iff {F tab : ZFSet.{u}} (ht : tab ∈ M.carrier) :
    IsTable M F tab ↔ IsFunction tab ∧ IsFiniteIn M.carrier (dom tab) ∧
      TabFunsD tab F (st pNorm.Full) := by
  unfold IsTable
  rw [tabFunsD_iff]
  have hd : dom tab ∈ M.carrier := dom_mem ht
  constructor
  · rintro ⟨-, hf, hfin, hk⟩
    exact ⟨hf, CohenSymmetry.finite_in hd hfin, hk⟩
  · rintro ⟨hf, hfin, hk⟩
    exact ⟨ht, hf, hfin.finite, hk⟩

/-- `IsTable M F tab`, definable in `F, tab` at `0, 1`. -/
theorem definable_isTable : DefinablePred M.carrier (fun ρ ↦ IsTable M (ρ 0) (ρ 1)) := by
  have ht := M.model.trans
  have hn := TransitiveModel.nonempty (M := M.carrier)
  have hFull : (st pNorm.Full : ZFSet.{u}) ∈ M.carrier := iPar_mem 4
  have h1 := (Delta0Pred.isFunction ht hn 1).toDefinable
  have h2 : DefinablePred M.carrier (fun ρ ↦ ∃ d ∈ M.carrier, d = dom (ρ 1) ∧
      IsFiniteIn M.carrier d) :=
    DefinablePred.ex ((Delta0Pred.isDom ht hn 2 0).toDefinable.and
      ((show DefinablePred M.carrier (fun ρ ↦ IsFiniteIn M.carrier (ρ 0)) from
        definable1_isFiniteIn).reindex fun _ ↦ 0))
  have h3 : DefinablePred M.carrier (fun ρ ↦ TabFunsD (ρ 1) (ρ 0) (st pNorm.Full)) :=
    ((tabFunsD_pure 2 1 0).toDefinablePred.spec hFull).of_iff fun _ _ ↦ Iff.rfl
  refine (h1.and (h2.and h3)).of_iff fun ρ hρ ↦ ?_
  rw [isTable_iff M (hρ 1)]
  exact ⟨fun ⟨a, ⟨d, _, hd, b⟩, c⟩ ↦ ⟨a, hd ▸ b, c⟩,
    fun ⟨a, b, c⟩ ↦ ⟨a, ⟨_, dom_mem (hρ 1), rfl, b⟩, c⟩⟩

/-! #### `BitsRead` -/

/-- The parameters of the `BitsRead` body. -/
def bEnv (τ ct cF cn : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => gDot (csIterPoset M (iterSpec M) hβ).P ∅
  | 1 => τ
  | 2 => ct
  | 3 => cF
  | 4 => cn
  | _ => check ∅ (ThroughSet M hβ)

theorem bits_body_iff {φ : ZFFormula} (hφ : ∀ (T : Set ZFSet.{u}), IsTransitiveClass T →
      ∀ (ρ : ℕ → ZFSet.{u}), (∀ i, ρ i ∈ T) →
        (Realize T φ ρ ↔ BitsBodyD (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)))
    {τ n F tab : ZFSet.{u}} (hτM : τ ∈ M.carrier)
    (hτN : IsName (csIterPoset M (iterSpec M) hβ).P τ) (hn : n ∈ M.carrier) (hF : F ∈ M.carrier)
    (htab : IsTable M F tab) {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (iterSpec M) hβ) G) :
    (∀ i, bEnv M hβ τ (check ∅ tab) (check ∅ F) (check ∅ n) i ∈ M.carrier ∧
      IsName (csIterPoset M (iterSpec M) hβ).P (bEnv M hβ τ (check ∅ tab) (check ∅ F)
        (check ∅ n) i)) ∧
    (Realize (genericExtension M.carrier (csIterPoset M (iterSpec M) hβ).P G) φ
        (val G ∘ bEnv M hβ τ (check ∅ tab) (check ∅ F) (check ∅ n)) ↔
      ((∃ f ∈ dom tab, OnBranch M G F f) ∧ ∀ f ∈ dom tab, OnBranch M G F f →
        ∀ k ∈ n, ZFSet.pair k (apply (apply tab f) k) ∈ val G τ)) := by
  let P := csIterPoset M (iterSpec M) hβ
  have h0 : (∅ : ZFSet.{u}) ∈ G := hG.one_mem
  have hρ (i : ℕ) : bEnv M hβ τ (check ∅ tab) (check ∅ F) (check ∅ n) i ∈ M.carrier ∧
      IsName P.P (bEnv M hβ τ (check ∅ tab) (check ∅ F) (check ∅ n) i) := by
    rcases i with _ | _ | _ | _ | _ | i
    · exact ⟨gDot_mem P, isName_gDot P.one_mem_P⟩
    · exact ⟨hτM, hτN⟩
    · exact name_data M hβ htab.1
    · exact name_data M hβ hF
    · exact name_data M hβ hn
    · exact name_data M hβ (throughSet_mem M hβ)
  refine ⟨hρ, (hφ _ (M.extend P hG).model.trans
    (val G ∘ bEnv M hβ τ (check ∅ tab) (check ∅ F) (check ∅ n))
    fun i ↦ ⟨_, (hρ i).1, (hρ i).2, rfl⟩).trans ?_⟩
  have hgd : val G (gDot P.P ∅) = genericSet P G := val_gDot hG.toIsFilter
  change BitsBodyD (val G (gDot P.P ∅)) (val G τ) (val G (check ∅ tab)) (val G (check ∅ F))
    (val G (check ∅ n)) (val G (check ∅ (ThroughSet M hβ))) ↔ _
  rw [hgd, val_check h0, val_check h0, val_check h0, val_check h0]
  refine (table_iff htab.2.1 (fun f ↦ OBd (genericSet P G) F f (ThroughSet M hβ))
    (fun _ w ↦ ∀ k ∈ n, PairApplyD k w (val G τ))).symm.trans ?_
  have hob (f : ZFSet.{u}) (hf : f ∈ dom tab) :
      OBd (genericSet P G) F f (ThroughSet M hβ) ↔ OnBranch M G F f :=
    (onBranch_iff_oBd M hβ (fun _ ↦ mem_genericSet hG.subset) hG.subset
      (htab.2.2.2 f hf)).symm
  simp only [pairApplyD_iff]
  exact and_congr (exists_congr fun f ↦ and_congr_right fun hf ↦ hob f hf)
    (forall₂_congr fun f hf ↦ imp_congr (hob f hf) Iff.rfl)

theorem bitsRead_forces : ∃ φ : ZFFormula, ∀ {τ n F q : ZFSet.{u}},
    q ∈ (csIterPoset M (iterSpec M) hβ).P → τ ∈ M.carrier →
    IsName (csIterPoset M (iterSpec M) hβ).P τ → n ∈ M.carrier → F ∈ M.carrier →
    (BitsRead M hβ τ n F q ↔ ∃ tab ∈ M.carrier, IsTable M F tab ∧
      Forces (csIterPoset M (iterSpec M) hβ) φ q
        (bEnv M hβ τ (check ∅ tab) (check ∅ F) (check ∅ n))) := by
  obtain ⟨φ, -, hφ⟩ := (bitsBodyD_pure.{u}).exists_formula
  refine ⟨φ, fun {τ n F q} hq hτM hτN hn hF ↦ ?_⟩
  unfold BitsRead ReadsBy
  constructor
  · rintro ⟨tab, htab, hall⟩
    obtain ⟨hρ, -⟩ := bits_body_iff M hβ hφ hτM hτN hn hF htab
      (Classical.choose_spec (exists_generic M _ hq)).1
    refine ⟨tab, htab.1, htab, (forces_iff_forall_generic M _ φ hq (fun i ↦ (hρ i).1)
      fun i ↦ (hρ i).2).mpr fun G hG hg ↦ ?_⟩
    exact ((bits_body_iff M hβ hφ hτM hτN hn hF htab hG).2).mpr (hall G hG hg)
  · rintro ⟨tab, -, htab, hforce⟩
    refine ⟨tab, htab, fun G hG hg ↦ ?_⟩
    obtain ⟨hρ, hiff⟩ := bits_body_iff M hβ hφ hτM hτN hn hF htab hG
    exact hiff.mp ((forces_iff_forall_generic M _ φ hq (fun i ↦ (hρ i).1)
      fun i ↦ (hρ i).2).mp hforce G hG hg)

private def bMap : ℕ → ℕ
  | 0 => 9
  | 1 => 0
  | 2 => 6
  | 3 => 4
  | 4 => 3
  | 5 => 2
  | _ => 1

/-- **`BitsRead` is definable**, in `τ, n, F, q` at `0, 1, 2, 3`, for conditions `q` and names
`τ` of the iteration. -/
theorem definable_bitsRead : DefinablePred M.carrier (fun ρ ↦
    ρ 3 ∈ (csIterPoset M (iterSpec M) hβ).P ∧ IsName (csIterPoset M (iterSpec M) hβ).P (ρ 0) ∧
      BitsRead M hβ (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  obtain ⟨φ, hφ⟩ := bitsRead_forces M hβ
  let P := csIterPoset M (iterSpec M) hβ
  have h0 := TransitiveModel.empty_mem M.carrier
  have hgd := gDot_mem P
  have hcT := check_mem h0 (throughSet_mem M hβ)
  have hck : DefinablePred M.carrier (fun ρ ↦ ρ 1 = check ∅ (ρ 0)) := definable2_check h0
  -- after `tab, ct, cF, cn`: `cn, cF, ct, tab, τ, n, F, q` at `0, …, 7`
  have hF := ((definable_forces_map P φ bMap).spec hgd).spec hcT
  have h := (DefinablePred.mem_const P.P_mem 3).and ((show DefinablePred M.carrier
    (fun ρ ↦ IsName P.P (ρ 0)) from definable1_isName P.P_mem).and
    (DefinablePred.ex (((definable_isTable M).reindex fun | 0 => 3 | _ => 0).and
      (DefinablePred.ex ((hck.reindex fun | 0 => 1 | _ => 0).and
        (DefinablePred.ex ((hck.reindex fun | 0 => 5 | _ => 0).and
          (DefinablePred.ex ((hck.reindex fun | 0 => 5 | _ => 0).and hF)))))))))
  refine h.of_iff fun ρ hρ ↦ and_congr_right fun hq ↦ and_congr_right fun hτ ↦ ?_
  rw [hφ hq (hρ 0) hτ (hρ 1) (hρ 2)]
  constructor
  · rintro ⟨tab, htM, htab, ct, -, hct, cF, -, hcF, cn, -, hcn, hf⟩
    have hct' : ct = check ∅ tab := hct
    have hcF' : cF = check ∅ (ρ 2) := hcF
    have hcn' : cn = check ∅ (ρ 1) := hcn
    subst hct' hcF' hcn'
    exact ⟨tab, htM, htab, cast (by env_eq) hf⟩
  · rintro ⟨tab, htM, htab, hf⟩
    refine ⟨tab, htM, htab, _, check_mem h0 htM, rfl, _, check_mem h0 (hρ 2), rfl, _,
      check_mem h0 (hρ 1), rfl, ?_⟩
    exact cast (by env_eq) hf

/-! #### `TreeRead` -/

/-- The body of `TreeRead` for a filter `G`, a tree `s` and a table. -/
def TreeBody (G : Set ZFSet.{u}) (s tab F h : ZFSet.{u}) : Prop :=
  (∃ f ∈ dom tab, OnBranch M G F f) ∧
    ∀ f ∈ dom tab, OnBranch M G F f → ∀ y, HeightLe h y → (y ∈ s ↔ y ∈ apply tab f)

/-- The parameters of the `TreeRead` body, with the generic of the poset `R`. -/
def tEnv (R : ForcingPoset M.carrier) (σ ct cF csh : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => gDot R.P ∅
  | 1 => σ
  | 2 => ct
  | 3 => cF
  | 4 => check ∅ (ThroughSet M hβ)
  | 5 => check ∅ (st pNorm.Full)
  | 6 => check ∅ (graph LongGe)
  | _ => csh

theorem tree_body_iff {φ : ZFFormula} (hφ : ∀ (T : Set ZFSet.{u}), IsTransitiveClass T →
      ∀ (ρ : ℕ → ZFSet.{u}), (∀ i, ρ i ∈ T) →
        (Realize T φ ρ ↔ TreeBodyD (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7)))
    {γ : ZFSet.{u}} (hγ : γ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) (hγβ : γ ⊆ β)
    {σ h F tab : ZFSet.{u}} (hσM : σ ∈ M.carrier)
    (hσN : IsName (csIterPoset M (iterSpec M) hγ).P σ) (hh : h ∈ M.carrier) (hF : F ∈ M.carrier)
    (htab : IsTable M F tab) {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (iterSpec M) hγ) G) :
    (∀ i, tEnv M hβ (csIterPoset M (iterSpec M) hγ) σ (check ∅ tab) (check ∅ F)
        (check ∅ (insert h h)) i ∈ M.carrier ∧
      IsName (csIterPoset M (iterSpec M) hγ).P (tEnv M hβ (csIterPoset M (iterSpec M) hγ) σ
        (check ∅ tab) (check ∅ F) (check ∅ (insert h h)) i)) ∧
    (Realize (genericExtension M.carrier (csIterPoset M (iterSpec M) hγ).P G) φ
        (val G ∘ tEnv M hβ (csIterPoset M (iterSpec M) hγ) σ (check ∅ tab) (check ∅ F)
          (check ∅ (insert h h))) ↔ TreeBody M G (val G σ) tab F h) := by
  let R := csIterPoset M (iterSpec M) hγ
  have h0 : (∅ : ZFSet.{u}) ∈ G := hG.one_mem
  have hRβ : R.P ⊆ (csIterPoset M (iterSpec M) hβ).P :=
    csIterP_mono (iterSpec M) (csIter_mem_M (iterSpec M) hγ) (csIter_mem_M (iterSpec M) hβ) hγβ
  have hρ (i : ℕ) : tEnv M hβ R σ (check ∅ tab) (check ∅ F) (check ∅ (insert h h)) i ∈ M.carrier ∧
      IsName R.P (tEnv M hβ R σ (check ∅ tab) (check ∅ F) (check ∅ (insert h h)) i) := by
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    · exact ⟨gDot_mem R, isName_gDot R.one_mem_P⟩
    · exact ⟨hσM, hσN⟩
    · exact name_data M hγ htab.1
    · exact name_data M hγ hF
    · exact name_data M hγ (throughSet_mem M hβ)
    · exact name_data M hγ (iPar_mem 4)
    · exact name_data M hγ (iPar_mem 7)
    · exact name_data M hγ (TransitiveModel.insert_mem hh hh)
  refine ⟨hρ, (hφ _ (M.extend R hG).model.trans
    (val G ∘ tEnv M hβ R σ (check ∅ tab) (check ∅ F) (check ∅ (insert h h)))
    fun i ↦ ⟨_, (hρ i).1, (hρ i).2, rfl⟩).trans ?_⟩
  have hgd : val G (gDot R.P ∅) = genericSet R G := val_gDot hG.toIsFilter
  change TreeBodyD (val G (gDot R.P ∅)) (val G σ) (val G (check ∅ tab)) (val G (check ∅ F))
    (val G (check ∅ (ThroughSet M hβ))) (val G (check ∅ (st pNorm.Full)))
    (val G (check ∅ (graph LongGe))) (val G (check ∅ (insert h h))) ↔ _
  rw [hgd, val_check h0, val_check h0, val_check h0, val_check h0, val_check h0, val_check h0]
  refine (table_iff htab.2.1 (fun f ↦ OBd (genericSet R G) F f (ThroughSet M hβ))
    (fun _ x ↦ ∀ y ∈ (st pNorm.Full : ZFSet.{u}), ZFSet.pair (insert h h) y ∉
      (graph LongGe : ZFSet.{u}) → (y ∈ val G σ ↔ y ∈ x))).symm.trans ?_
  have hob (f : ZFSet.{u}) (hf : f ∈ dom tab) :
      OBd (genericSet R G) F f (ThroughSet M hβ) ↔ OnBranch M G F f :=
    (onBranch_iff_oBd M hβ (fun _ ↦ mem_genericSet hG.subset) (fun x hx ↦ hRβ (hG.subset hx))
      (htab.2.2.2 f hf)).symm
  unfold TreeBody HeightLe
  exact and_congr (exists_congr fun f ↦ and_congr_right fun hf ↦ hob f hf)
    (forall₂_congr fun f hf ↦ imp_congr (hob f hf)
      ⟨fun H y ⟨hy, hn⟩ ↦ H y hy hn, fun H y hy hn ↦ H y ⟨hy, hn⟩⟩)

theorem treeRead_forces : ∃ φ : ZFFormula, ∀ {ξ h F q : ZFSet.{u}}
    (hξ : ξ ∈ aleph2In M.carrier), q ∈ (csIterPoset M (iterSpec M) hβ).P → ξ ∈ dom q →
    h ∈ M.carrier → F ∈ M.carrier →
    (TreeRead M hξ h F q ↔ F ⊆ ξ ∧ ∃ tab ∈ M.carrier, IsTable M F tab ∧
      Forces (csIterPoset M (iterSpec M) hβ) φ (restrict q ξ)
        (tEnv M hβ (csIterPoset M (iterSpec M) hβ) (apply q ξ) (check ∅ tab) (check ∅ F)
          (check ∅ (insert h h)))) := by
  obtain ⟨φ, -, hφ⟩ := (treeBodyD_pure.{u}).exists_formula
  refine ⟨φ, fun {ξ h F q} hξ hq hd hh hF ↦ ?_⟩
  obtain ⟨hc, hσM, hσN, hsub, -⟩ := coord_data M hβ hξ hq hd
  have hξ' := ZFSet.mem_insert_of_mem (aleph2In M.carrier) hξ
  have hPβ : (PreP M hξ).P ⊆ (csIterPoset M (iterSpec M) hβ).P :=
    csIterP_mono (iterSpec M) (csIter_mem_M (iterSpec M) hξ') (csIter_mem_M (iterSpec M) hβ) hsub
  have hcβ := hPβ hc
  have hσR := TopologyByExample.Forcing.TreeIterLocal.name_lift hPβ hσN
  unfold TreeRead ReadsBy
  refine and_congr_right fun hFξ ↦ exists_congr fun tab ↦ ?_
  constructor
  · rintro ⟨htab, hall⟩
    refine ⟨htab.1, htab, ?_⟩
    obtain ⟨hρβ, -⟩ := tree_body_iff M hβ hφ hβ (fun _ h ↦ h) hσM hσR.1 hh hF htab
      (Classical.choose_spec (exists_generic M _ hcβ)).1
    refine (forces_iff_forall_generic M _ φ hcβ (fun i ↦ (hρβ i).1)
      fun i ↦ (hρβ i).2).mpr fun G hG hg ↦ ?_
    have hK := csIter_generic_restrict (iterSpec M) hξ' hβ hsub hG
    refine (tree_body_iff M hβ hφ hβ (fun _ h ↦ h) hσM hσR.1 hh hF htab hG).2.mpr ?_
    have hB := hall _ hK ⟨hc, hg⟩
    unfold TreeBody
    simp only [hσR.2 G, onBranch_restrict M hβ hξ hsub hG hFξ] at hB
    exact hB
  · rintro ⟨-, htab, hforce⟩
    refine ⟨htab, fun H hH hh' ↦ ?_⟩
    obtain ⟨hρξ, hiffξ⟩ := tree_body_iff M hβ hφ hξ' hsub hσM hσN hh hF htab hH
    refine hiffξ.mp ((forall_generic_restrict_iff (iterSpec M) hξ' hβ hsub φ hc
      (fun i ↦ (hρξ i).1) (fun i ↦ (hρξ i).2)).mpr (fun G hG hg ↦ ?_) H hH hh')
    have hK := csIter_generic_restrict (iterSpec M) hξ' hβ hsub hG
    obtain ⟨hρβ, hiffβ⟩ := tree_body_iff M hβ hφ hβ (fun _ h ↦ h) hσM hσR.1 hh hF htab hG
    refine (tree_body_iff M hβ hφ hξ' hsub hσM hσN hh hF htab hK).2.mpr ?_
    have hB := hiffβ.mp ((forces_iff_forall_generic M _ φ hcβ (fun i ↦ (hρβ i).1)
      fun i ↦ (hρβ i).2).mp hforce G hG hg)
    unfold TreeBody at hB ⊢
    simp only [hσR.2 G, onBranch_restrict M hβ hξ hsub hG hFξ]
    exact hB

private def tMap : ℕ → ℕ
  | 0 => 10
  | 1 => 0
  | 2 => 9
  | 3 => 7
  | 4 => 6
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | _ => 4

/-- **`TreeRead` is definable**, in `ξ, h, F, q` at `0, 1, 2, 3`, for conditions `q` with
`ξ ∈ dom q`. -/
theorem definable_treeRead : DefinablePred M.carrier (fun ρ ↦
    ρ 3 ∈ (csIterPoset M (iterSpec M) hβ).P ∧ ρ 0 ∈ dom (ρ 3) ∧
      ∃ hξ : ρ 0 ∈ aleph2In M.carrier, TreeRead M hξ (ρ 1) (ρ 2) (ρ 3)) := by
  obtain ⟨φ, hφ⟩ := treeRead_forces M hβ
  let P := csIterPoset M (iterSpec M) hβ
  have ht := M.model.trans
  have hn := TransitiveModel.nonempty (M := M.carrier)
  have h0 := TransitiveModel.empty_mem M.carrier
  have hck : DefinablePred M.carrier (fun ρ ↦ ρ 1 = check ∅ (ρ 0)) := definable2_check h0
  have hc1 := gDot_mem P
  have hc2 := check_mem h0 (throughSet_mem M hβ)
  have hc3 := check_mem h0 (iPar_mem 4 : (st pNorm.Full : ZFSet.{u}) ∈ M.carrier)
  have hc4 := check_mem h0 (iPar_mem 7 : (graph LongGe : ZFSet.{u}) ∈ M.carrier)
  -- after `c, σ, tab, ct, cF, s, cs`: `cs, s, cF, ct, tab, σ, c, ξ, h, F, q` at `0, …, 10`
  have hF := ((((definable_forces_map P φ tMap).spec hc1).spec hc2).spec hc3).spec hc4
  have e7 := DefinablePred.ex ((hck.reindex fun | 0 => 1 | _ => 0).and hF)
  have e6 := DefinablePred.ex ((Delta0Pred.isSucc ht hn 7 0).toDefinable.and e7)
  have e5 := DefinablePred.ex ((hck.reindex fun | 0 => 7 | _ => 0).and e6)
  have e4 := DefinablePred.ex ((hck.reindex fun | 0 => 1 | _ => 0).and e5)
  have e3 := DefinablePred.ex (((definable_isTable M).reindex fun | 0 => 5 | _ => 0).and e4)
  have e2 := DefinablePred.ex ((Delta0Pred.pair_mem ht hn 2 0 5).toDefinable.and e3)
  have e1 := DefinablePred.ex ((Delta0Pred.isRestrict ht hn 4 1 0).toDefinable.and e2)
  have h := (DefinablePred.mem_const P.P_mem 3).and ((Delta0Pred.mem_dom ht hn 0 3).toDefinable.and
    ((Delta0Pred.subset ht hn 2 0).toDefinable.and e1))
  refine h.of_iff fun ρ hρ ↦ and_congr_right fun hq ↦ ?_
  have hfun := ((mem_csIterP (iterSpec M) hβ).mp hq).2.1
  constructor
  · rintro ⟨hd, hFξ, c, -, hc, σ, -, hσ, tab, htM, htab, ct, -, hct, cF, -, hcF, s, -, hs, cs, -,
      hcs, hf⟩
    have hc' : c = restrict (ρ 3) (ρ 0) := hc
    have hσ' : apply (ρ 3) (ρ 0) = σ := apply_eq_of_mem hfun hσ
    have hct' : ct = check ∅ tab := hct
    have hcF' : cF = check ∅ (ρ 2) := hcF
    have hs' : s = insert (ρ 1) (ρ 1) := hs
    have hcs' : cs = check ∅ s := hcs
    subst hc' hσ' hct' hcF' hs' hcs'
    have hξ := coord_lt M hβ hq hd
    refine ⟨hd, hξ, (hφ hξ hq hd (hρ 1) (hρ 2)).mpr ⟨hFξ, tab, htM, htab, ?_⟩⟩
    exact cast (by env_eq) hf
  · rintro ⟨hd, hξ, hT⟩
    obtain ⟨hFξ, tab, htM, htab, hf⟩ := (hφ hξ hq hd (hρ 1) (hρ 2)).mp hT
    have hsM := TransitiveModel.insert_mem (hρ 1) (hρ 1)
    refine ⟨hd, hFξ, _, restrict_mem (hρ 3) (hρ 0), rfl, _, apply_mem (hρ 3) (hρ 0),
      pair_apply_mem hfun hd, tab, htM, htab, _, check_mem h0 htM, rfl, _, check_mem h0 (hρ 2),
      rfl, _, hsM, rfl, _, check_mem h0 hsM, rfl, ?_⟩
    exact cast (by env_eq) hf

/-! #### `Activated` -/

/-- The parameters of the `Activated` test. -/
def aEnv (σ cL : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => σ
  | 1 => cL
  | 2 => check ∅ (graph LongGe)
  | 3 => check ∅ (graph IsFst)
  | 4 => check ∅ (graph NorGe)
  | 5 => check ∅ (graph IsKid)
  | 6 => check ∅ ZFSet.omega
  | _ => check ∅ (en (4 : ℕ))

theorem activated_forces : ∃ φ : ZFFormula, ∀ {ξ L q : ZFSet.{u}}
    (hξ : ξ ∈ aleph2In M.carrier), q ∈ (csIterPoset M (iterSpec M) hβ).P → ξ ∈ dom q →
    L ∈ M.carrier →
    (Activated M hξ L q ↔ L ∈ ZFSet.omega.{u} ∧
      Forces (csIterPoset M (iterSpec M) hβ) φ (restrict q ξ) (aEnv (apply q ξ) (check ∅ L))) := by
  obtain ⟨φ, hφ⟩ := uniform_pure (M := M) (iterSpec M) stemNormD_pure
  refine ⟨φ, fun {ξ L q} hξ hq hd hL ↦ ?_⟩
  obtain ⟨hc, hσM, hσN, hsub, -⟩ := coord_data M hβ hξ hq hd
  have hω : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have hρ (i : ℕ) : aEnv (apply q ξ) (check ∅ L) i ∈ M.carrier ∧
      IsName (PreP M hξ).P (aEnv (apply q ξ) (check ∅ L) i) := by
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    · exact ⟨hσM, hσN⟩
    · exact check_data M hξ hL
    · exact check_data M hξ (iPar_mem 7)
    · exact check_data M hξ (iPar_mem 8)
    · exact check_data M hξ (iPar_mem 11)
    · exact check_data M hξ (iPar_mem 12)
    · exact check_data M hξ hω
    · exact check_data M hξ (M.model.trans hω (en_mem_omega (4 : ℕ)))
  have key := hφ (ZFSet.mem_insert_of_mem _ hξ) hβ hsub hc (fun i ↦ (hρ i).1)
    (fun i ↦ (hρ i).2)
  have hpt (G : Set ZFSet.{u}) (hG : IsGeneric (PreP M hξ) G) :
      StemNormOn (val G (apply q ξ)) L ↔ StemNormD (val G (apply q ξ)) (val G (check ∅ L))
        (val G (check ∅ (graph LongGe))) (val G (check ∅ (graph IsFst)))
        (val G (check ∅ (graph NorGe))) (val G (check ∅ (graph IsKid)))
        (val G (check ∅ ZFSet.omega)) (val G (check ∅ (en (4 : ℕ)))) := by
    have h0 : (∅ : ZFSet.{u}) ∈ G := hG.one_mem
    simp only [val_check h0]
    exact Iff.rfl
  refine Iff.trans ?_ (and_congr_right fun _ ↦ key.symm)
  unfold Activated
  exact ⟨fun ⟨hL, _, h⟩ ↦ ⟨hL, fun G hG hg ↦ (hpt G hG).mp (h G hG hg)⟩,
    fun ⟨hL, h⟩ ↦ ⟨hL, hd, fun G hG hg ↦ (hpt G hG).mpr (h G hG hg)⟩⟩

private def aMap : ℕ → ℕ
  | 0 => 8
  | 1 => 7
  | 2 => 6
  | 3 => 0
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 4
  | _ => 5

/-- **`Activated` is definable**, in `ξ, L, q` at `0, 1, 2`, for conditions `q`. -/
theorem definable_activated : DefinablePred M.carrier (fun ρ ↦
    ρ 2 ∈ (csIterPoset M (iterSpec M) hβ).P ∧
      ∃ hξ : ρ 0 ∈ aleph2In M.carrier, Activated M hξ (ρ 1) (ρ 2)) := by
  obtain ⟨φ, hφ⟩ := activated_forces M hβ
  let P := csIterPoset M (iterSpec M) hβ
  have ht := M.model.trans
  have hn := TransitiveModel.nonempty (M := M.carrier)
  have h0 := TransitiveModel.empty_mem M.carrier
  have hω : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have hck : DefinablePred M.carrier (fun ρ ↦ ρ 1 = check ∅ (ρ 0)) := definable2_check h0
  have k1 := check_mem h0 (iPar_mem 7 : (graph LongGe : ZFSet.{u}) ∈ M.carrier)
  have k2 := check_mem h0 (iPar_mem 8 : (graph IsFst : ZFSet.{u}) ∈ M.carrier)
  have k3 := check_mem h0 (iPar_mem 11 : (graph NorGe : ZFSet.{u}) ∈ M.carrier)
  have k4 := check_mem h0 (iPar_mem 12 : (graph IsKid : ZFSet.{u}) ∈ M.carrier)
  have k5 := check_mem h0 hω
  have k6 := check_mem h0 (ht hω (en_mem_omega (4 : ℕ)) : (en (4 : ℕ) : ZFSet.{u}) ∈ M.carrier)
  -- after `c, σ, cL`: `cL, σ, c, ξ, L, q` at `0, …, 5`
  have hF := ((((((definable_forces_map P φ aMap).spec k1).spec k2).spec k3).spec k4).spec
    k5).spec k6
  have h := (DefinablePred.mem_const P.P_mem 2).and ((DefinablePred.mem_const hω 1).and
    ((Delta0Pred.mem_dom ht hn 0 2).toDefinable.and
    (DefinablePred.ex ((Delta0Pred.isRestrict ht hn 3 1 0).toDefinable.and
      (DefinablePred.ex ((Delta0Pred.pair_mem ht hn 2 0 4).toDefinable.and
        (DefinablePred.ex ((hck.reindex fun | 0 => 4 | _ => 0).and hF))))))))
  refine h.of_iff fun ρ hρ ↦ and_congr_right fun hq ↦ ?_
  have hfun := ((mem_csIterP (iterSpec M) hβ).mp hq).2.1
  constructor
  · rintro ⟨hL, hd, c, -, hc, σ, -, hσ, cL, -, hcL, hf⟩
    have hc' : c = restrict (ρ 2) (ρ 0) := hc
    have hσ' : apply (ρ 2) (ρ 0) = σ := apply_eq_of_mem hfun hσ
    have hcL' : cL = check ∅ (ρ 1) := hcL
    subst hc' hσ' hcL'
    have hξ := coord_lt M hβ hq hd
    refine ⟨hξ, (hφ hξ hq hd (hρ 1)).mpr ⟨hL, ?_⟩⟩
    exact cast (by env_eq) hf
  · rintro ⟨hξ, hA⟩
    have hd : ρ 0 ∈ dom (ρ 2) := hA.2.1
    obtain ⟨hL, hf⟩ := (hφ hξ hq hd (hρ 1)).mp hA
    refine ⟨hL, hd, _, restrict_mem (hρ 2) (hρ 0), rfl, _, apply_mem (hρ 2) (hρ 0),
      pair_apply_mem hfun hd, _, check_mem h0 (hρ 1), rfl, ?_⟩
    exact cast (by env_eq) hf

end Readings

end

end E1154.CTM.Iterand
