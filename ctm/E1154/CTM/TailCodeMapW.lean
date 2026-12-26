import E1154.CTM.TailEvalW

/-!
# Code maps for the coordinates of a condition (WP3b, for `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 step 4): the raw data of a condition in
table form (`rawW`, `TailCodeW.lean`) number the coordinates of the condition by natural
numbers. The numbering is a function in the ground model, injective on the support, with an
inverse in the ground model. A condition `q` has countable support in `M` (`mem_csIterP`), so
such a numbering exists, with even numbers (`exists_codeMapW_even`); and a numbering of the
support of `q₀` by even numbers extends to any `q` whose support contains that of `q₀`, the new
coordinates getting odd numbers (`exists_codeMapW_ext`).

* `eOf ecode ξ`: the number of the coordinate `ξ` under the code map `ecode`;
* `preOf pset c`: the coordinate with number `c` under the inverse map `pset`;
* `CodeMapW M q ecode pset`: both maps lie in `M`, `ecode` is a function from the support of
  `q` to `ω`, injective, and `pset` is a function inverting it;
* `codeMapW_of`: an injective function from the support to `ω` in `M` is a code map, with the
  converse relation as inverse;
* `exists_codeMapW_even`, `exists_codeMapW_ext` (and the forms `_of` with the support in `M`
  and countable in `M` as hypotheses);
* `rawW_ok_of_codeMapW`: `rawW_ok` for the numbering of a code map.

The numbers `2 · f(ξ) + k` for an injection `f` of the support into `ω` in `M` are taken by
separation over `dom q × ω`; the defining formula uses ordinal addition, definable in `M`
(`definable3_ordAdd`), and `ordAdd (zfNat m) (zfNat n) = zfNat (m + n)`.

Search record (26 Dec 2026): topology-by-example (`IsCountableIn`, `HasInjectionIn`,
`IsInjection.apply_inj`, `invFunc`, `pair_mem_invFunc`, `invFunc_mem`, `ordAdd_zfNat`,
`definable3_ordAdd`, `mem_omega_iff`, `TransitiveModel.sep_mem_of_definable`, `mem_csIterP`);
this repository: `TailEvalW` (`rawW_ok`), `ArithPure` (the pattern of separation by a
definable formula). Neither has numberings of the support of a condition. New: everything
below.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TransitiveModel FilterMiller

/-! ### The maps -/

/-- The number of the coordinate `ξ` under the code map `ecode`. -/
noncomputable def eOf (ecode ξ : ZFSet.{u}) : ℕ := nt (apply ecode ξ)

/-- The coordinate with number `c` under the inverse map `pset`. -/
noncomputable def preOf (pset : ZFSet.{u}) (c : ℕ) : ZFSet.{u} := apply pset (zfNat c)

/-- **A code map for the coordinates of `q`.** Both maps lie in `M`; `ecode` is a function
from the support of `q` to `ω`, injective; `pset` is a function inverting it. -/
structure CodeMapW (M : CTM.{u}) (q ecode pset : ZFSet.{u}) : Prop where
  ecode_mem : ecode ∈ M.carrier
  pset_mem : pset ∈ M.carrier
  isFunc : ZFSet.IsFunc (dom q) ZFSet.omega ecode
  pset_fun : IsFunction pset
  inj : Set.InjOn (eOf ecode) (dom q)
  inv : ∀ ξ ∈ dom q, preOf pset (eOf ecode ξ) = ξ

theorem CodeMapW.isFunction {M : CTM.{u}} {q ecode pset : ZFSet.{u}}
    (h : CodeMapW M q ecode pset) : IsFunction ecode :=
  isFunction_of_isFunc h.isFunc

theorem CodeMapW.dom_eq {M : CTM.{u}} {q ecode pset : ZFSet.{u}}
    (h : CodeMapW M q ecode pset) : dom ecode = dom q :=
  dom_eq_of_isFunc h.isFunc

theorem CodeMapW.apply_mem_omega {M : CTM.{u}} {q ecode pset : ZFSet.{u}}
    (h : CodeMapW M q ecode pset) {ξ : ZFSet.{u}} (hξ : ξ ∈ dom q) :
    apply ecode ξ ∈ ZFSet.omega :=
  apply_mem_codomain h.isFunc hξ

theorem CodeMapW.apply_eq {M : CTM.{u}} {q ecode pset : ZFSet.{u}}
    (h : CodeMapW M q ecode pset) {ξ : ZFSet.{u}} (hξ : ξ ∈ dom q) :
    apply ecode ξ = zfNat (eOf ecode ξ) :=
  (zfNat_nt (h.apply_mem_omega hξ)).symm

/-! ### Arithmetic on `ω` -/

theorem ordAdd_two_mul_add {y : ZFSet.{u}} (hy : y ∈ ZFSet.omega) (k : ℕ) :
    ordAdd (ordAdd y y) (zfNat k) = zfNat (2 * nt y + k) := by
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hy
  rw [ordAdd_zfNat, ordAdd_zfNat, nt_zfNat, two_mul]

theorem ordAdd_self_mem_omega {y : ZFSet.{u}} (hy : y ∈ ZFSet.omega) :
    ordAdd y y ∈ ZFSet.omega := by
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hy
  rw [ordAdd_zfNat]
  exact zfNat_mem_omega _

/-! ### The relation `x ↦ 2 · f(x) + b` -/

/-- The relation `x ↦ 2 · f(x) + b` on the members of `a` outside `d`. -/
noncomputable def codeRel (a d f b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ x ∈ a, ∃ y ∈ (ZFSet.omega : ZFSet.{u}), ∃ w ∈ (ZFSet.omega : ZFSet.{u}),
      ∃ z ∈ (ZFSet.omega : ZFSet.{u}), p = ZFSet.pair x z ∧ x ∉ d ∧ ZFSet.pair x y ∈ f ∧
        w = ordAdd y y ∧ z = ordAdd w b)
    (ZFSet.prod a ZFSet.omega)

theorem pair_mem_codeRel {a d f b x z : ZFSet.{u}} :
    ZFSet.pair x z ∈ codeRel a d f b ↔ x ∈ a ∧ z ∈ ZFSet.omega ∧ x ∉ d ∧
      ∃ y ∈ (ZFSet.omega : ZFSet.{u}), ZFSet.pair x y ∈ f ∧ z = ordAdd (ordAdd y y) b := by
  unfold codeRel
  rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨⟨hx, hz⟩, x', _, y, hy, w, _, z', _, hp, hd, hxy, hw, hz'⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp
    refine ⟨hx, hz, hd, y, hy, hxy, ?_⟩
    rw [hz', hw]
  · rintro ⟨hx, hz, hd, y, hy, hxy, hz'⟩
    exact ⟨⟨hx, hz⟩, x, hx, y, hy, ordAdd y y, ordAdd_self_mem_omega hy, z, hz, rfl, hd, hxy,
      rfl, hz'⟩

theorem codeRel_mem {M : Set ZFSet.{u}} [TransitiveModel M] {a d f b : ZFSet.{u}}
    (ha : a ∈ M) (hd : d ∈ M) (hf : f ∈ M) (hb : b ∈ M) : codeRel a d f b ∈ M := by
  have hT := TransitiveModel.trans (M := M)
  have hN := TransitiveModel.nonempty (M := M)
  have hω := TransitiveModel.omega_mem (M := M)
  have hA : DefinablePred M (fun ρ => ρ 2 = ordAdd (ρ 0) (ρ 1)) := definable3_ordAdd
  have h4 : DefinablePred M (fun ρ => ρ 1 = ordAdd (ρ 2) (ρ 2)) :=
    (hA.reindex fun | 0 => 2 | 1 => 2 | _ => 1).of_iff fun _ _ => Iff.rfl
  have h5 : DefinablePred M (fun ρ => ρ 0 = ordAdd (ρ 1) b) :=
    ((hA.reindex fun | 0 => 2 | 1 => 0 | _ => 1).spec hb).of_iff fun _ _ => Iff.rfl
  have hbody : DefinablePred M (fun ρ => ρ 4 = ZFSet.pair (ρ 3) (ρ 0) ∧ ρ 3 ∉ d ∧
      ZFSet.pair (ρ 3) (ρ 2) ∈ f ∧ ρ 1 = ordAdd (ρ 2) (ρ 2) ∧ ρ 0 = ordAdd (ρ 1) b) :=
    (Delta0Pred.isPair hT hN 3 0 4).toDefinable.and
      ((Delta0Pred.mem_const hd 3).not.toDefinable.and
        ((Delta0Pred.pair_mem_const hT hN hf 3 2).toDefinable.and (h4.and h5)))
  have hP : Definable1 M (fun p => ∃ x ∈ a, ∃ y ∈ (ZFSet.omega : ZFSet.{u}),
      ∃ w ∈ (ZFSet.omega : ZFSet.{u}), ∃ z ∈ (ZFSet.omega : ZFSet.{u}),
        p = ZFSet.pair x z ∧ x ∉ d ∧ ZFSet.pair x y ∈ f ∧ w = ordAdd y y ∧
          z = ordAdd w b) :=
    (DefinablePred.bex_const hT ha (DefinablePred.bex_const hT hω
      (DefinablePred.bex_const hT hω (DefinablePred.bex_const hT hω hbody)))).of_iff
      fun _ _ => Iff.rfl
  unfold codeRel
  exact TransitiveModel.sep_mem_of_definable hP (TransitiveModel.prod_mem ha hω)

/-- For `f : a' → ω` and `x ∈ a'`, the relation `codeRel a d f (zfNat k)` relates `x` exactly to
`2 · f(x) + k`, when `x ∈ a` and `x ∉ d`. -/
theorem pair_mem_codeRel_iff {a a' d f x z : ZFSet.{u}} {k : ℕ}
    (hf : ZFSet.IsFunc a' ZFSet.omega f) (hx : x ∈ a') :
    ZFSet.pair x z ∈ codeRel a d f (zfNat k) ↔
      x ∈ a ∧ x ∉ d ∧ z = zfNat (2 * nt (apply f x) + k) := by
  have hfn := isFunction_of_isFunc hf
  have hfx : apply f x ∈ ZFSet.omega := apply_mem_codomain hf hx
  rw [pair_mem_codeRel]
  constructor
  · rintro ⟨hxa, -, hxd, y, hy, hxy, rfl⟩
    rw [← apply_eq_of_mem hfn hxy]
    exact ⟨hxa, hxd, ordAdd_two_mul_add hfx k⟩
  · rintro ⟨hxa, hxd, rfl⟩
    refine ⟨hxa, zfNat_mem_omega _, hxd, apply f x, hfx,
      pair_apply_mem hfn ((dom_eq_of_isFunc hf).symm ▸ hx), (ordAdd_two_mul_add hfx k).symm⟩

/-! ### Code maps from injective functions -/

section CodeMap

variable (M : CTM.{u})

/-- An injective function from the support of `q` to `ω` in `M` is a code map, with the
converse relation as inverse. -/
theorem codeMapW_of {q ecode : ZFSet.{u}} (hdq : dom q ∈ M.carrier) (heM : ecode ∈ M.carrier)
    (hF : ZFSet.IsFunc (dom q) ZFSet.omega ecode) (hinj : Set.InjOn (eOf ecode) (dom q)) :
    CodeMapW M q ecode (invFunc (dom q) ZFSet.omega ecode) := by
  have hefn := isFunction_of_isFunc hF
  have hval (ξ : ZFSet.{u}) (hξ : ξ ∈ dom q) : apply ecode ξ ∈ ZFSet.omega :=
    apply_mem_codomain hF hξ
  have hpair (ξ : ZFSet.{u}) (hξ : ξ ∈ dom q) : ZFSet.pair ξ (apply ecode ξ) ∈ ecode :=
    pair_apply_mem hefn ((dom_eq_of_isFunc hF).symm ▸ hξ)
  have hpfun : IsFunction (invFunc (dom q) ZFSet.omega ecode) := by
    refine ⟨fun p hp => ?_, fun c x₁ x₂ h₁ h₂ => ?_⟩
    · have hp' : p ∈ ZFSet.prod ZFSet.omega (dom q) := ZFSet.sep_subset hp
      obtain ⟨c, _, x, _, rfl⟩ := ZFSet.mem_prod.mp hp'
      exact ⟨c, x, rfl⟩
    · obtain ⟨hx₁, -, hc₁⟩ := pair_mem_invFunc.mp h₁
      obtain ⟨hx₂, -, hc₂⟩ := pair_mem_invFunc.mp h₂
      refine hinj hx₁ hx₂ ?_
      show nt (apply ecode x₁) = nt (apply ecode x₂)
      rw [apply_eq_of_mem hefn hc₁, apply_eq_of_mem hefn hc₂]
  refine ⟨heM, invFunc_mem hdq TransitiveModel.omega_mem heM, hF, hpfun, hinj,
    fun ξ hξ => ?_⟩
  show apply (invFunc (dom q) ZFSet.omega ecode) (zfNat (nt (apply ecode ξ))) = ξ
  rw [zfNat_nt (hval ξ hξ)]
  exact apply_eq_of_mem hpfun (pair_mem_invFunc.mpr ⟨hξ, hval ξ hξ, hpair ξ hξ⟩)

/-- **A code map with even numbers**, for a support in `M` that is countable in `M`. -/
theorem exists_codeMapW_even_of {q : ZFSet.{u}} (hdq : dom q ∈ M.carrier)
    (hc : IsCountableIn M.carrier (dom q)) :
    ∃ ecode pset, CodeMapW M q ecode pset ∧ ∀ ξ ∈ dom q, Even (eOf ecode ξ) := by
  obtain ⟨f, hfM, hf⟩ := hc
  have hfF := hf.1
  set ecode := codeRel (dom q) ∅ f (zfNat 0) with hecode
  have h0M : zfNat.{u} 0 ∈ M.carrier :=
    TransitiveModel.trans TransitiveModel.omega_mem (zfNat_mem_omega 0)
  have heM : ecode ∈ M.carrier :=
    codeRel_mem hdq (TransitiveModel.empty_mem M.carrier) hfM h0M
  have hmem (ξ z : ZFSet.{u}) (hξ : ξ ∈ dom q) :
      ZFSet.pair ξ z ∈ ecode ↔ z = zfNat (2 * nt (apply f ξ) + 0) := by
    rw [hecode, pair_mem_codeRel_iff hfF hξ]
    exact ⟨fun h => h.2.2, fun h => ⟨hξ, ZFSet.notMem_empty ξ, h⟩⟩
  have hF : ZFSet.IsFunc (dom q) ZFSet.omega ecode := by
    refine ⟨ZFSet.sep_subset, fun ξ hξ => ⟨zfNat (2 * nt (apply f ξ) + 0),
      (hmem ξ _ hξ).mpr rfl, fun z hz => (hmem ξ z hξ).mp hz⟩⟩
  have hefn := isFunction_of_isFunc hF
  have hval (ξ : ZFSet.{u}) (hξ : ξ ∈ dom q) : eOf ecode ξ = 2 * nt (apply f ξ) := by
    show nt (apply ecode ξ) = _
    rw [apply_eq_of_mem hefn ((hmem ξ _ hξ).mpr rfl), nt_zfNat, add_zero]
  have hinj : Set.InjOn (eOf ecode) (dom q) := by
    intro ξ hξ η hη h
    have h' : nt (apply f ξ) = nt (apply f η) := by
      have := h
      rw [hval ξ hξ, hval η hη] at this
      omega
    refine IsInjection.apply_inj hf hξ hη ?_
    rw [← zfNat_nt (apply_mem_codomain hfF hξ), ← zfNat_nt (apply_mem_codomain hfF hη), h']
  refine ⟨ecode, _, codeMapW_of M hdq heM hF hinj, fun ξ hξ => ?_⟩
  rw [hval ξ hξ]
  exact even_two_mul _

/-- **Extending a code map with even numbers**: the old coordinates keep their numbers, the new
ones get odd numbers. -/
theorem exists_codeMapW_ext_of {q₀ e₀ p₀ q : ZFSet.{u}} (hdq : dom q ∈ M.carrier)
    (hc : IsCountableIn M.carrier (dom q)) (hsub : dom q₀ ⊆ dom q)
    (h₀ : CodeMapW M q₀ e₀ p₀) (hev : ∀ ξ ∈ dom q₀, Even (eOf e₀ ξ)) :
    ∃ ecode pset, CodeMapW M q ecode pset ∧ (∀ ξ ∈ dom q₀, eOf ecode ξ = eOf e₀ ξ) ∧
      ∀ ξ ∈ dom q, ξ ∉ dom q₀ → Odd (eOf ecode ξ) := by
  obtain ⟨f, hfM, hf⟩ := hc
  have hfF := hf.1
  have he₀F := h₀.isFunc
  have he₀fn := isFunction_of_isFunc he₀F
  have hd₀M : dom q₀ ∈ M.carrier := by
    rw [← dom_eq_of_isFunc he₀F]
    exact dom_mem h₀.ecode_mem
  set ecode := e₀ ∪ codeRel (dom q) (dom q₀) f (zfNat 1) with hecode
  have h1M : zfNat.{u} 1 ∈ M.carrier :=
    TransitiveModel.trans TransitiveModel.omega_mem (zfNat_mem_omega 1)
  have heM : ecode ∈ M.carrier :=
    TransitiveModel.union_mem h₀.ecode_mem (codeRel_mem hdq hd₀M hfM h1M)
  have hold (ξ z : ZFSet.{u}) (hξ : ξ ∈ dom q₀) :
      ZFSet.pair ξ z ∈ ecode ↔ z = apply e₀ ξ := by
    rw [hecode, ZFSet.mem_union, pair_mem_codeRel_iff hfF (hsub hξ)]
    constructor
    · rintro (h | ⟨-, hn, -⟩)
      · exact (apply_eq_of_mem he₀fn h).symm
      · exact absurd hξ hn
    · rintro rfl
      exact Or.inl (pair_apply_mem he₀fn ((dom_eq_of_isFunc he₀F).symm ▸ hξ))
  have hnew (ξ z : ZFSet.{u}) (hξ : ξ ∈ dom q) (hn : ξ ∉ dom q₀) :
      ZFSet.pair ξ z ∈ ecode ↔ z = zfNat (2 * nt (apply f ξ) + 1) := by
    rw [hecode, ZFSet.mem_union, pair_mem_codeRel_iff hfF hξ]
    constructor
    · rintro (h | ⟨-, -, h⟩)
      · exact absurd (ZFSet.pair_mem_prod.mp (he₀F.1 h)).1 hn
      · exact h
    · intro h
      exact Or.inr ⟨hξ, hn, h⟩
  have hF : ZFSet.IsFunc (dom q) ZFSet.omega ecode := by
    refine ⟨fun p hp => ?_, fun ξ hξ => ?_⟩
    · rcases ZFSet.mem_union.mp hp with h | h
      · obtain ⟨x, hx, z, hz, rfl⟩ := ZFSet.mem_prod.mp (he₀F.1 h)
        exact ZFSet.pair_mem_prod.mpr ⟨hsub hx, hz⟩
      · exact ZFSet.sep_subset h
    · by_cases hn : ξ ∈ dom q₀
      · exact ⟨apply e₀ ξ, (hold ξ _ hn).mpr rfl, fun z hz => (hold ξ z hn).mp hz⟩
      · exact ⟨zfNat (2 * nt (apply f ξ) + 1), (hnew ξ _ hξ hn).mpr rfl,
          fun z hz => (hnew ξ z hξ hn).mp hz⟩
  have hefn := isFunction_of_isFunc hF
  have hvold (ξ : ZFSet.{u}) (hξ : ξ ∈ dom q₀) : eOf ecode ξ = eOf e₀ ξ := by
    show nt (apply ecode ξ) = nt (apply e₀ ξ)
    rw [apply_eq_of_mem hefn ((hold ξ _ hξ).mpr rfl)]
  have hvnew (ξ : ZFSet.{u}) (hξ : ξ ∈ dom q) (hn : ξ ∉ dom q₀) :
      eOf ecode ξ = 2 * nt (apply f ξ) + 1 := by
    show nt (apply ecode ξ) = _
    rw [apply_eq_of_mem hefn ((hnew ξ _ hξ hn).mpr rfl), nt_zfNat]
  have hinj : Set.InjOn (eOf ecode) (dom q) := by
    intro ξ hξ η hη h
    have hξq : ξ ∈ dom q := hξ
    have hηq : η ∈ dom q := hη
    by_cases hξ₀ : ξ ∈ dom q₀ <;> by_cases hη₀ : η ∈ dom q₀
    · refine h₀.inj hξ₀ hη₀ ?_
      have := h
      rwa [hvold ξ hξ₀, hvold η hη₀] at this
    · exfalso
      obtain ⟨r, hr⟩ := hev ξ hξ₀
      have := h
      rw [hvold ξ hξ₀, hvnew η hηq hη₀] at this
      omega
    · exfalso
      obtain ⟨r, hr⟩ := hev η hη₀
      have := h
      rw [hvnew ξ hξq hξ₀, hvold η hη₀] at this
      omega
    · have h' : nt (apply f ξ) = nt (apply f η) := by
        have := h
        rw [hvnew ξ hξq hξ₀, hvnew η hηq hη₀] at this
        omega
      refine IsInjection.apply_inj hf hξq hηq ?_
      rw [← zfNat_nt (apply_mem_codomain hfF hξq), ← zfNat_nt (apply_mem_codomain hfF hηq), h']
  refine ⟨ecode, _, codeMapW_of M hdq heM hF hinj, hvold, fun ξ hξ hn => ?_⟩
  rw [hvnew ξ hξ hn]
  exact odd_two_mul_add_one _

variable {β : ZFSet.{u}} (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

/-- **A code map with even numbers** for a condition. -/
theorem exists_codeMapW_even {q : ZFSet.{u}} (hq : q ∈ (csIterPoset M (iterSpec M) hβ).P) :
    ∃ ecode pset, CodeMapW M q ecode pset ∧ ∀ ξ ∈ dom q, Even (eOf ecode ξ) := by
  obtain ⟨hqM, -, -, hc, -⟩ := (mem_csIterP (iterSpec M) hβ).mp hq
  exact exists_codeMapW_even_of M (dom_mem hqM) hc

/-- **Extending a code map with even numbers** to a condition whose support contains the old
support. -/
theorem exists_codeMapW_ext {q₀ e₀ p₀ q : ZFSet.{u}}
    (hq : q ∈ (csIterPoset M (iterSpec M) hβ).P) (hsub : dom q₀ ⊆ dom q)
    (h₀ : CodeMapW M q₀ e₀ p₀) (hev : ∀ ξ ∈ dom q₀, Even (eOf e₀ ξ)) :
    ∃ ecode pset, CodeMapW M q ecode pset ∧ (∀ ξ ∈ dom q₀, eOf ecode ξ = eOf e₀ ξ) ∧
      ∀ ξ ∈ dom q, ξ ∉ dom q₀ → Odd (eOf ecode ξ) := by
  obtain ⟨hqM, -, -, hc, -⟩ := (mem_csIterP (iterSpec M) hβ).mp hq
  exact exists_codeMapW_ext_of M (dom_mem hqM) hc hsub h₀ hev

/-- `rawW_ok` for the numbering of a code map. -/
theorem rawW_ok_of_codeMapW {τ θ q TT BT LT ecode pset : ZFSet.{u}}
    (hv : ValidW M hβ τ θ q TT BT LT) (hc : CodeMapW M q ecode pset) {Bfz Bent Bbit : Set ℕ}
    (hB : ∀ j, {n | Nat.pair j n ∈ Bent}.Finite) :
    (rawW θ q TT LT (eOf ecode) (preOf pset) Bfz Bent Bbit).Ok :=
  rawW_ok M hβ hv hc.inj hc.inv hB

end CodeMap

end E1154.CTM.Iterand
