import E1154.CTM.TailRound
import TopologyByExample.Forcing.CohenSymmetry.Finite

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
  have hρR i := TreeIterLocal.name_lift hPR (hρN i)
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
  (∀ y ∈ x, ∀ y' ∈ x, ZFSet.pair L y ∉ LG → ZFSet.pair L y' ∉ LG →
      (∀ j ∈ w, ZFSet.pair j y ∈ LG ↔ ZFSet.pair j y' ∈ LG) → y = y') ∧
    NormGeOn w LG Fs Nr Kd x four L

theorem stemNormD_pure : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦
    StemNormD (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7)) :=
  ((PureDelta0.ball 0 (PureDelta0.ball 1 ((PureDelta0.pair_mem 3 1 4).not.imp ((PureDelta0.pair_mem 3 0 4).not.imp
    ((PureDelta0.ball 8 ((PureDelta0.pair_mem 0 2 5).iff (PureDelta0.pair_mem 0 1 5))).imp (PureDelta0.eq 1 0)))))).and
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

end E1154.CTM.Iterand
