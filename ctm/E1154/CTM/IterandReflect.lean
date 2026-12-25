import E1154.CTM.IterandStageReflect
import E1154.CTM.IterandSpec

/-!
# Lemma `reflect` of the paper (WP2, for WP3's `StagesIn.Reflect`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §7, Lemma `reflect`): for a function `f` of the
final model on real codes and a real `B` of the final model, there is a stage `α < ω₂` whose
model contains `B` and the restriction of `f` to the reals of that model.

`reflect_stage` proves this for every countable support iteration `spec` of length `ω₂` over a
countable transitive model of `CH` whose iterands satisfy the isomorphism condition, for
functions from reals to pairs of reals (the form agreed with WP3), and with the stage models of
`generic_upTo`. `iterSpec_reflect_stage` is the instance for the paper's iteration.

The proof follows the paper's. The graph of `f` is coded as a set `codedGraph` of reals of the
final model: the pair `(x, (a, b))` becomes the subset `code x a b` of `ω × ω` that carries `x`,
`a`, `b` on the rows `0`, `1`, `2`. A ground name `σ` for this set is fixed. The test "the code of
`(x, f x)` has a trace below `γ`" (`StageReflect.Trace`: the generic filter below `γ` already
forces the membership of an early name of the code in `σ`) is reflected with
`StageReflect.reflect` to one stage `α` of uncountable cofinality. In the model of that stage the
traced codes form a set (`trace_early_def`), and decoding them (`decoded`) gives exactly the
restriction of `f` to the reals of the stage.

## Search record (25 Dec 2026)

topology-by-example@bc1c08a: `millerReflect_approximation` (`Miller/Reflect.lean`) is the
closest statement (values of a function of the final model at reals of a stage lie in the
stage); it is stated for the Miller iteration and does not give the restriction as a set. Its
machinery is parametrised in `IterandStageReflect`. `ProperIteration.exists_stage_of_subset`
puts a small subset of a ground set in late stages, which does not give closure points. Mathlib
has no forcing. No other formalisation of this lemma was found (`gh search code` for
`reflect` with `csIterPoset`, `generic_upTo`).
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TransitiveModel ProperIteration ForcingToolkit.CTM.StageReflect

/-! ### Coding pairs of reals by reals -/

/-- `c ⊆ ω × ω` carries `x`, `a`, `b` on the rows `0`, `1`, `2`. -/
def Tagged (c x a b : ZFSet.{u}) : Prop :=
  ∀ n ∈ ZFSet.omega, (ZFSet.pair (zfNat 0) n ∈ c ↔ n ∈ x) ∧
    (ZFSet.pair (zfNat 1) n ∈ c ↔ n ∈ a) ∧ (ZFSet.pair (zfNat 2) n ∈ c ↔ n ∈ b)

/-- The real coding `x`, `a`, `b`. -/
noncomputable def code (x a b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun w ↦ ∃ n ∈ ZFSet.omega, (w = ZFSet.pair (zfNat 0) n ∧ n ∈ x) ∨
    (w = ZFSet.pair (zfNat 1) n ∧ n ∈ a) ∨ (w = ZFSet.pair (zfNat 2) n ∧ n ∈ b))
    (ZFSet.prod ZFSet.omega ZFSet.omega)

variable {c x a b x' a' b' : ZFSet.{u}}

theorem pair_mem_code {k : ℕ} {n : ZFSet.{u}} :
    ZFSet.pair (zfNat k) n ∈ code x a b ↔
      n ∈ ZFSet.omega ∧ ((k = 0 ∧ n ∈ x) ∨ (k = 1 ∧ n ∈ a) ∨ (k = 2 ∧ n ∈ b)) := by
  rw [code, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨⟨-, hn⟩, m, -, h⟩
    refine ⟨hn, ?_⟩
    rcases h with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e <;>
      rw [← e2] at h
    · exact .inl ⟨zfNat_injective e1, h⟩
    · exact .inr (.inl ⟨zfNat_injective e1, h⟩)
    · exact .inr (.inr ⟨zfNat_injective e1, h⟩)
  · rintro ⟨hn, h⟩
    refine ⟨⟨zfNat_mem_omega k, hn⟩, n, hn, ?_⟩
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact .inl ⟨rfl, h⟩
    · exact .inr (.inl ⟨rfl, h⟩)
    · exact .inr (.inr ⟨rfl, h⟩)

theorem tagged_code : Tagged (code x a b) x a b := fun n hn ↦
  ⟨by rw [pair_mem_code]; simp [hn], by rw [pair_mem_code]; simp [hn],
    by rw [pair_mem_code]; simp [hn]⟩

theorem code_subset : code x a b ⊆ ZFSet.prod ZFSet.omega ZFSet.omega := ZFSet.sep_subset

theorem Tagged.unique (h : Tagged c x a b) (h' : Tagged c x' a' b') (hx : x ⊆ ZFSet.omega)
    (hx' : x' ⊆ ZFSet.omega) (ha : a ⊆ ZFSet.omega) (ha' : a' ⊆ ZFSet.omega)
    (hb : b ⊆ ZFSet.omega) (hb' : b' ⊆ ZFSet.omega) : x = x' ∧ a = a' ∧ b = b' := by
  refine ⟨ZFSet.ext fun n ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩, ZFSet.ext fun n ↦ ⟨fun hn ↦ ?_,
    fun hn ↦ ?_⟩, ZFSet.ext fun n ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩⟩
  · exact (h' n (hx hn)).1.mp ((h n (hx hn)).1.mpr hn)
  · exact (h n (hx' hn)).1.mp ((h' n (hx' hn)).1.mpr hn)
  · exact (h' n (ha hn)).2.1.mp ((h n (ha hn)).2.1.mpr hn)
  · exact (h n (ha' hn)).2.1.mp ((h' n (ha' hn)).2.1.mpr hn)
  · exact (h' n (hb hn)).2.2.mp ((h n (hb hn)).2.2.mpr hn)
  · exact (h n (hb' hn)).2.2.mp ((h' n (hb' hn)).2.2.mpr hn)

/-- The row `k` of `c`. -/
noncomputable def row (c : ZFSet.{u}) (k : ℕ) : ZFSet.{u} :=
  ZFSet.sep (fun n ↦ ZFSet.pair (zfNat k) n ∈ c) ZFSet.omega

theorem Tagged.eq_row₀ (h : Tagged c x a b) (hx : x ⊆ ZFSet.omega) : x = row c 0 := by
  ext n
  rw [row, ZFSet.mem_sep]
  exact ⟨fun hn ↦ ⟨hx hn, (h n (hx hn)).1.mpr hn⟩, fun ⟨hn, hc⟩ ↦ (h n hn).1.mp hc⟩

theorem Tagged.eq_row₁ (h : Tagged c x a b) (ha : a ⊆ ZFSet.omega) : a = row c 1 := by
  ext n
  rw [row, ZFSet.mem_sep]
  exact ⟨fun hn ↦ ⟨ha hn, (h n (ha hn)).2.1.mpr hn⟩, fun ⟨hn, hc⟩ ↦ (h n hn).2.1.mp hc⟩

theorem Tagged.eq_row₂ (h : Tagged c x a b) (hb : b ⊆ ZFSet.omega) : b = row c 2 := by
  ext n
  rw [row, ZFSet.mem_sep]
  exact ⟨fun hn ↦ ⟨hb hn, (h n (hb hn)).2.2.mpr hn⟩, fun ⟨hn, hc⟩ ↦ (h n hn).2.2.mp hc⟩

section Model

variable {N : Set ZFSet.{u}} [TransitiveModel N] {f g P : ZFSet.{u}}

theorem mem_of_pair_mem_left (h : ZFSet.pair x a ∈ N) : x ∈ N :=
  trans (trans h (show ({x} : ZFSet.{u}) ∈ ZFSet.pair x a by simp [ZFSet.pair])) (by simp)

theorem mem_of_pair_mem_right (h : ZFSet.pair x a ∈ N) : a ∈ N :=
  trans (trans h (show ({x, a} : ZFSet.{u}) ∈ ZFSet.pair x a by simp [ZFSet.pair])) (by simp)

/-- The rows `zfNat k` belong to every transitive model; `zfdef` finds them as hypotheses. -/
theorem zfNat_mem (k : ℕ) : (zfNat k : ZFSet.{u}) ∈ N := trans omega_mem (zfNat_mem_omega k)

theorem row_mem (hc : c ∈ N) (k : ℕ) : row c k ∈ N := by
  have := zfNat_mem (N := N) k
  unfold row
  exact sep_mem_of_definable (by zfdef) omega_mem

theorem code_mem (hx : x ∈ N) (ha : a ∈ N) (hb : b ∈ N) : code x a b ∈ N := by
  have := zfNat_mem (N := N) 0
  have := zfNat_mem (N := N) 1
  have := zfNat_mem (N := N) 2
  unfold code
  exact sep_mem_of_definable (by zfdef) (prod_mem omega_mem omega_mem)

variable (N) in
/-- The graph of a function from reals to pairs of reals, coded as a set of reals of `N`. -/
noncomputable def codedGraph (f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun c ↦ ∃ z ∈ f, ∃ x ∈ N, ∃ a ∈ N, ∃ b ∈ N,
      z = ZFSet.pair x (ZFSet.pair a b) ∧ Tagged c x a b)
    (powersetIn N (ZFSet.prod ZFSet.omega ZFSet.omega))

theorem codedGraph_mem (hf : f ∈ N) : codedGraph N f ∈ N := by
  have := zfNat_mem (N := N) 0
  have := zfNat_mem (N := N) 1
  have := zfNat_mem (N := N) 2
  unfold codedGraph Tagged
  exact sep_mem_of_definable (by zfdef) (powersetIn_mem (prod_mem omega_mem omega_mem))

variable (N) in
/-- The pairs `(x, (a, b))` of members of `P` coded by members of `g`. -/
noncomputable def decoded (g P : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z ↦ ∃ c ∈ g, ∃ x ∈ N, ∃ a ∈ N, ∃ b ∈ N,
      z = ZFSet.pair x (ZFSet.pair a b) ∧ Tagged c x a b)
    (ZFSet.prod P (ZFSet.prod P P))

theorem decoded_mem (hg : g ∈ N) (hP : P ∈ N) : decoded N g P ∈ N := by
  have := zfNat_mem (N := N) 0
  have := zfNat_mem (N := N) 1
  have := zfNat_mem (N := N) 2
  unfold decoded Tagged
  exact sep_mem_of_definable (by zfdef) (prod_mem hP (prod_mem hP hP))

end Model

theorem exists_upper {M : CTM.{u}} {β γ : ZFSet.{u}} (hβ : β ∈ aleph2In M.carrier)
    (hγ : γ ∈ aleph2In M.carrier) : ∃ δ ∈ aleph2In M.carrier, β ⊆ δ ∧ γ ⊆ δ := by
  rcases (isOrdinal_aleph2In.mem hβ).mem_trichotomous (isOrdinal_aleph2In.mem hγ) with
    hl | rfl | hl
  · exact ⟨γ, hγ, (isOrdinal_aleph2In.mem hγ).isTransitive _ hl, fun _ h ↦ h⟩
  · exact ⟨β, hβ, fun _ h ↦ h, fun _ h ↦ h⟩
  · exact ⟨β, hβ, fun _ h ↦ h, (isOrdinal_aleph2In.mem hβ).isTransitive _ hl⟩

/-! ### Lemma `reflect` -/

/-- **Lemma `reflect`.** For a function `f` of the final model from reals to pairs of reals
and a real `B` of the final model, some stage `α < ω₂` contains `B` and the restriction of `f`
to its reals. -/
theorem reflect_stage {M : CTM.{u}} {spec : CSIterSpec M (aleph2In M.carrier)}
    (hAll : AllPic spec) (hCH : CHIn M.carrier) {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M spec (ZFSet.mem_insert _ _)) G) {f B : ZFSet.{u}}
    (hf : f ∈ (M.extend _ hG).carrier) (hfun : IsFunction f)
    (hdom : dom f ⊆ ZFSet.powerset ZFSet.omega)
    (hran : ∀ y ∈ ran f, ∃ a b, y = ZFSet.pair a b ∧ a ⊆ ZFSet.omega ∧ b ⊆ ZFSet.omega)
    (hB : B ∈ (M.extend _ hG).carrier) (hBω : B ⊆ ZFSet.omega) :
    ∃ α, ∃ hα : α ∈ aleph2In M.carrier, B ∈ (M.extend _ (generic_upTo hG hα)).carrier ∧
      restrict f (powersetIn (M.extend _ (generic_upTo hG hα)).carrier ZFSet.omega) ∈
        (M.extend _ (generic_upTo hG hα)).carrier := by
  have hf' : f ∈ (finalModel M spec hG).carrier := hf
  have hB' : B ∈ (finalModel M spec hG).carrier := hB
  have hz : ZFSet.prod ZFSet.omega.{u} ZFSet.omega ∈ M.carrier := prod_mem omega_mem omega_mem
  have hzc : IsCountableIn M.carrier (ZFSet.prod ZFSet.omega.{u} ZFSet.omega) :=
    hasInjectionIn_omega_prod_omega
  have hzN := ground_subset M spec hG hz
  -- the values of `f` are pairs of reals, and its arguments are reals
  have hval {x v : ZFSet.{u}} (h : ZFSet.pair x v ∈ f) :
      x ⊆ ZFSet.omega ∧ ∃ a b, v = ZFSet.pair a b ∧ a ⊆ ZFSet.omega ∧ b ⊆ ZFSet.omega :=
    ⟨ZFSet.mem_powerset.mp (hdom (mem_dom.mpr ⟨v, h⟩)), hran v (mem_ran.mpr ⟨x, h⟩)⟩
  have hval2 {x a b : ZFSet.{u}} (h : ZFSet.pair x (ZFSet.pair a b) ∈ f) :
      x ⊆ ZFSet.omega ∧ a ⊆ ZFSet.omega ∧ b ⊆ ZFSet.omega := by
    obtain ⟨hx, a₀, b₀, he, ha, hb⟩ := hval h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hx, ha, hb⟩
  -- a ground name for the coded graph
  have hgN : codedGraph (finalModel M spec hG).carrier f ∈ (finalModel M spec hG).carrier :=
    codedGraph_mem hf'
  obtain ⟨σ, hσM, hσn, hσv⟩ := hgN
  have hgN : codedGraph (finalModel M spec hG).carrier f ∈ (finalModel M spec hG).carrier :=
    codedGraph_mem hf'
  have hC : ({σ} : ZFSet.{u}) ∈ M.carrier := singleton_mem hσM
  have hσC : σ ∈ ({σ} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  have hσN := ground_subset M spec hG hσM
  -- the test
  have h0N := zfNat_mem (N := (finalModel M spec hG).carrier) 0
  have hd : Definable2 (finalModel M spec hG).carrier (fun x γ ↦
      Appears M spec G ZFSet.omega B γ ∧ (x ∈ dom f →
        ∃ c ∈ codedGraph (finalModel M spec hG).carrier f,
          (∀ n ∈ ZFSet.omega, (ZFSet.pair (zfNat 0) n ∈ c ↔ n ∈ x)) ∧
          Trace M spec G (ZFSet.prod ZFSet.omega ZFSet.omega) {σ} σ c γ)) := by
    zfdef [appears_def M spec hG omega_mem, trace_def M spec hG hz hC]
  have hex (x) (hx : x ∈ powersetIn (finalModel M spec hG).carrier ZFSet.omega) :
      ∃ β ∈ aleph2In M.carrier, Appears M spec G ZFSet.omega B β ∧ (x ∈ dom f →
        ∃ c ∈ codedGraph (finalModel M spec hG).carrier f,
          (∀ n ∈ ZFSet.omega, (ZFSet.pair (zfNat 0) n ∈ c ↔ n ∈ x)) ∧
          Trace M spec G (ZFSet.prod ZFSet.omega ZFSet.omega) {σ} σ c β) := by
    obtain ⟨β₁, hβ₁, hap⟩ := appears M spec hG hAll hCH omega_mem (hasInjectionIn_refl omega_mem)
      hB' hBω
    by_cases hxd : x ∈ dom f
    · obtain ⟨v, hxv⟩ := mem_dom.mp hxd
      obtain ⟨hxω, a, b, rfl, haω, hbω⟩ := hval hxv
      have hxN : x ∈ (finalModel M spec hG).carrier := ((mem_powersetIn omega_mem).mp hx).1
      have hvN := mem_of_pair_mem_right (trans hf' hxv)
      have hcN : code x a b ∈ (finalModel M spec hG).carrier :=
        code_mem hxN (mem_of_pair_mem_left hvN) (mem_of_pair_mem_right hvN)
      have hcP : code x a b ∈ powersetIn (finalModel M spec hG).carrier
          (ZFSet.prod ZFSet.omega ZFSet.omega) := (mem_powersetIn hzN).mpr ⟨hcN, code_subset⟩
      have hcg : code x a b ∈ codedGraph (finalModel M spec hG).carrier f :=
        ZFSet.mem_sep.mpr ⟨hcP, _, hxv, x, hxN, a, mem_of_pair_mem_left hvN, b,
          mem_of_pair_mem_right hvN, rfl, tagged_code⟩
      obtain ⟨β₂, hβ₂, htr⟩ := trace_eventually M spec hG hAll hCH hz hzc hC hσC hσn
        (by rw [hσv]; exact hcg) hcP
      obtain ⟨β, hβ, h₁, h₂⟩ := exists_upper hβ₁ hβ₂
      exact ⟨β, hβ, Appears.mono M spec hap h₁, fun _ ↦ ⟨_, hcg,
        fun n hn ↦ (tagged_code n hn).1, Trace.mono M spec htr h₂⟩⟩
    · exact ⟨β₁, hβ₁, hap, fun h ↦ (hxd h).elim⟩
  obtain ⟨α, hα, -, hT⟩ := reflect M spec hG hAll hCH omega_mem (hasInjectionIn_refl omega_mem)
    hd hex fun x _ β γ hs ⟨h₁, h₂⟩ ↦ ⟨Appears.mono M spec h₁ hs, fun hx ↦ by
      obtain ⟨c, hc, h0, ht⟩ := h₂ hx
      exact ⟨c, hc, h0, Trace.mono M spec ht hs⟩⟩
  -- the model of the stage
  have hω : ZFSet.omega.{u} ∈ (stage M spec hG hα).carrier := omega_mem
  have hP := powersetIn_mem hω
  have hzS := ground_stage M spec hG hα hz
  refine ⟨α, hα, (appears_iff M spec hG hα omega_mem hBω).mp
    (hT ∅ ((mem_powersetIn hω).mpr ⟨empty_mem _, ZFSet.empty_subset _⟩)).1, ?_⟩
  -- the traced codes form a set of the stage
  let g' := ZFSet.sep (fun c ↦ Trace M spec G (ZFSet.prod ZFSet.omega ZFSet.omega) {σ} σ c α)
    (powersetIn (stage M spec hG hα).carrier (ZFSet.prod ZFSet.omega ZFSet.omega))
  have hg' : g' ∈ (stage M spec hG hα).carrier :=
    sep_mem_of_definable (trace_early_def M spec hG hα hz hC hσC) (powersetIn_mem hzS)
  -- a traced code codes a pair of the graph, and lies in the stage
  have hsound {c : ZFSet.{u}} (hc : c ∈ g') : c ∈ (stage M spec hG hα).carrier ∧
      ∃ x a b, ZFSet.pair x (ZFSet.pair a b) ∈ f ∧ Tagged c x a b ∧ x ⊆ ZFSet.omega ∧
        a ⊆ ZFSet.omega ∧ b ⊆ ZFSet.omega := by
    obtain ⟨hcP, htr⟩ := ZFSet.mem_sep.mp hc
    have hcz := ((mem_powersetIn hzS).mp hcP).2
    obtain ⟨hcv, hcS⟩ := trace_sound M spec hG hα hz hC hσC hσn htr hcz
    rw [hσv] at hcv
    obtain ⟨-, z, hzf, x, -, a, -, b, -, rfl, htag⟩ := ZFSet.mem_sep.mp hcv
    exact ⟨hcS, x, a, b, hzf, htag, hval2 hzf⟩
  have hiff (z : ZFSet.{u}) :
      z ∈ restrict f (powersetIn (stage M spec hG hα).carrier ZFSet.omega) ↔
      z ∈ decoded (stage M spec hG hα).carrier g'
        (powersetIn (stage M spec hG hα).carrier ZFSet.omega) := by
    rw [mem_restrict, decoded, ZFSet.mem_sep]
    constructor
    · rintro ⟨hzf, x, hxP, v, rfl⟩
      obtain ⟨hxS, hxω⟩ := (mem_powersetIn hω).mp hxP
      obtain ⟨c, hcg, h0, htr⟩ := (hT x hxP).2 (mem_dom.mpr ⟨v, hzf⟩)
      obtain ⟨hcP, z', hz'f, x', -, a, -, b, -, rfl, htag⟩ := ZFSet.mem_sep.mp hcg
      obtain ⟨hx'ω, haω, hbω⟩ := hval2 hz'f
      have hxx : x' = x := ZFSet.ext fun n ↦
        ⟨fun h ↦ (h0 n (hx'ω h)).mp ((htag n (hx'ω h)).1.mpr h),
          fun h ↦ (htag n (hxω h)).1.mp ((h0 n (hxω h)).mpr h)⟩
      rw [hxx] at htag hz'f
      have hv : v = ZFSet.pair a b := hfun.2 _ _ _ hzf hz'f
      subst hv
      have hcz := ((mem_powersetIn hzN).mp hcP).2
      have hcS := (trace_sound M spec hG hα hz hC hσC hσn htr hcz).2
      have hcg' : c ∈ g' := ZFSet.mem_sep.mpr ⟨(mem_powersetIn hzS).mpr ⟨hcS, hcz⟩, htr⟩
      have haS : a ∈ (stage M spec hG hα).carrier := htag.eq_row₁ haω ▸ row_mem hcS 1
      have hbS : b ∈ (stage M spec hG hα).carrier := htag.eq_row₂ hbω ▸ row_mem hcS 2
      have haP := (mem_powersetIn hω).mpr ⟨haS, haω⟩
      have hbP := (mem_powersetIn hω).mpr ⟨hbS, hbω⟩
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨hxP, ZFSet.pair_mem_prod.mpr ⟨haP, hbP⟩⟩,
        c, hcg', x, hxS, a, haS, b, hbS, rfl, htag⟩
    · rintro ⟨hzP, c, hcg', x, -, a, -, b, -, rfl, htag⟩
      obtain ⟨hxP, hab⟩ := ZFSet.pair_mem_prod.mp hzP
      obtain ⟨haP, hbP⟩ := ZFSet.pair_mem_prod.mp hab
      obtain ⟨-, x', a', b', hf₀, htag', hx'ω, ha'ω, hb'ω⟩ := hsound hcg'
      obtain ⟨e₁, e₂, e₃⟩ := htag.unique htag' ((mem_powersetIn hω).mp hxP).2 hx'ω
        ((mem_powersetIn hω).mp haP).2 ha'ω ((mem_powersetIn hω).mp hbP).2 hb'ω
      rw [← e₁, ← e₂, ← e₃] at hf₀
      exact ⟨hf₀, x, hxP, _, rfl⟩
  have heq : restrict f (powersetIn (stage M spec hG hα).carrier ZFSet.omega) =
      decoded (stage M spec hG hα).carrier g'
        (powersetIn (stage M spec hG hα).carrier ZFSet.omega) := by
    ext z
    exact hiff z
  show restrict f (powersetIn (stage M spec hG hα).carrier ZFSet.omega) ∈
    (stage M spec hG hα).carrier
  rw [heq]
  exact decoded_mem hg' hP

/-- Lemma `reflect` for the paper's iteration. -/
theorem iterSpec_reflect_stage {M : CTM.{u}} (hCH : CHIn M.carrier) {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) {f B : ZFSet.{u}}
    (hf : f ∈ (M.extend _ hG).carrier) (hfun : IsFunction f)
    (hdom : dom f ⊆ ZFSet.powerset ZFSet.omega)
    (hran : ∀ y ∈ ran f, ∃ a b, y = ZFSet.pair a b ∧ a ⊆ ZFSet.omega ∧ b ⊆ ZFSet.omega)
    (hB : B ∈ (M.extend _ hG).carrier) (hBω : B ⊆ ZFSet.omega) :
    ∃ α, ∃ hα : α ∈ aleph2In M.carrier, B ∈ (M.extend _ (generic_upTo hG hα)).carrier ∧
      restrict f (powersetIn (M.extend _ (generic_upTo hG hα)).carrier ZFSet.omega) ∈
        (M.extend _ (generic_upTo hG hα)).carrier :=
  reflect_stage (iterSpec_allPic M) hCH hG hf hfun hdom hran hB hBω

end E1154.CTM.Iterand
