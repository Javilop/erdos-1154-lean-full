/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TopologyByExample.Forcing.Layer015
import TopologyByExample.Forcing.Layer007

/-!
# Generic unions of σ-closed families over an elementary collapse

Let `S ⪯ ZFSet` be a countable elementary substructure and `π` its Mostowski collapse, so that
`π '' S` is a countable transitive model of ZFC (topology-by-example, `Layer004`). This file shows:

* `π` fixes every subset of `ω`, and every countable set in `S` is a subset of `S`
  (`subset_of_countable`), so countable sets of reals in `S` are fixed by `π`;
* existential statements with a `Δ₀` matrix and parameters in `S` have witnesses in `S`
  (`exists_mem_of_pure`), and `Δ₀` properties are preserved by `π` (`pure_collapse_iff`);
* `exists_ctm_generic_union`: given a family `Q` of countable sets of reals with a least
  element, in which increasing sequences are bounded, and a family of "tasks" `t ⊆ ω` each with
  a dense set of conditions `{q | (t, q) ∈ D}`, there is a countable transitive model `N`
  containing a
  set `R = ⋃ G` for a directed `G ⊆ Q`, such that every task in `N` is met by some `q ∈ G`.
  The model is a generic extension of `π '' S` by the σ-closed poset `(Q ∩ S, ⊇)`, so it has
  no new reals.

The construction needs neither the continuum hypothesis nor any internal recursion: witnesses
come from elementarity, and genericity comes from forcing over the collapse.

## Search record (25 Dec 2026)

topology-by-example `bc1c08a`: `exists_countable_elementarySubstructure` (with `∅` as parameter
set only), `realize_elementarySubstructure_iff`, `realize_mostowskiCollapse_image`,
`transitiveModel_mostowskiCollapse_elementarySubstructure`, `PureDelta0`, `exists_generic`,
`sigmaClosed_powersetIn_omega_eq`; Mathlib
`FirstOrder.Language.exists_elementarySubstructure_card_eq`;
`gh search code` "mostowskiCollapse" (topology-by-example, OpenTuring, PaperLib, LeanPool): no
lemma that the collapse fixes hereditarily countable sets, and no generic-union theorem.
This file is generic (namespace `ForcingToolkit.CTM`, like WP1's `RealsCut`); it moves to
`Javilop/lean-forcing-toolkit` (`ForcingToolkit/CTM`) once that package depends on
topology-by-example.
-/

open TopologyByExample.Forcing FirstOrder FirstOrder.Language
open scoped Cardinal

universe u

namespace ForcingToolkit.CTM.Collapse

/-- Downward Löwenheim–Skolem for `ZFSet.{u}` with a countable set of parameters. -/
theorem exists_countable_elementarySubstructure_superset (s : Set ZFSet.{u})
    (hs : s.Countable) :
    ∃ S : setLang.ElementarySubstructure ZFSet.{u}, s ⊆ S ∧ (S : Set ZFSet.{u}).Countable := by
  have hinf : Infinite ZFSet.{u} := Infinite.of_injective zfNat.{u} zfNat_injective
  have hs' : #s ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hs.to_subtype
  have h1 : Cardinal.aleph0 ≤ (Cardinal.aleph0 : Cardinal.{0}) := le_rfl
  have h2 : Cardinal.lift.{0} #s ≤ Cardinal.lift.{u + 1} (Cardinal.aleph0 : Cardinal.{0}) := by
    simpa using hs'
  have h3 : Cardinal.lift.{0} setLang.card ≤
      Cardinal.lift.{0} (Cardinal.aleph0 : Cardinal.{0}) := by
    simpa using setLang_card_le_aleph0
  have h4 : Cardinal.lift.{u + 1} (Cardinal.aleph0 : Cardinal.{0}) ≤
      Cardinal.lift.{0} #ZFSet.{u} := by
    simp
  obtain ⟨S, hsS, hcard⟩ :=
    FirstOrder.Language.exists_elementarySubstructure_card_eq
      (L := setLang) (M := ZFSet.{u}) s Cardinal.aleph0 h1 h2 h3 h4
  refine ⟨S, hsS, ?_⟩
  rw [Set.countable_iff_exists_injective]
  have hmk : #S = Cardinal.aleph0 := by
    simpa using hcard
  exact Cardinal.le_aleph0_iff_set_countable.mp hmk.le |> fun h =>
    Set.countable_iff_exists_injective.mp (by simpa using h)

variable (S : setLang.ElementarySubstructure ZFSet.{u})

/-- The universe is a transitive class. -/
theorem isTransitiveClass_univ : IsTransitiveClass (Set.univ : Set ZFSet.{u}) :=
  fun _ _ _ _ => trivial

/-- Existential statements with a `Δ₀` matrix and parameters in `S` have witnesses in `S`. -/
theorem exists_mem_of_pure {P : (ℕ → ZFSet.{u}) → Prop} (hP : PureDelta0 P)
    {ρ : ℕ → ZFSet.{u}} (hρ : ∀ i, ρ i ∈ (S : Set ZFSet.{u})) (h : ∃ x, P (envCons x ρ)) :
    ∃ x ∈ (S : Set ZFSet.{u}), P (envCons x ρ) := by
  obtain ⟨φ, -, hφ⟩ := hP.exists_formula
  have hu : Realize (Set.univ : Set ZFSet.{u}) (.ex φ) ρ := by
    rw [realize_ex]
    obtain ⟨x, hx⟩ := h
    exact ⟨x, trivial, (hφ _ isTransitiveClass_univ _ fun _ => trivial).mpr hx⟩
  have hS := (realize_elementarySubstructure_iff S (.ex φ) ρ hρ).mpr hu
  rw [realize_ex] at hS
  obtain ⟨x, hxS, hx⟩ := hS
  have hρx : ∀ i, envCons x ρ i ∈ (S : Set ZFSet.{u}) := fun i => by
    cases i with
    | zero => exact hxS
    | succ i => exact hρ i
  refine ⟨x, hxS, ?_⟩
  exact (hφ _ isTransitiveClass_univ _ fun _ => trivial).mp
    ((realize_elementarySubstructure_iff S φ (envCons x ρ) hρx).mp hx)

/-- `Δ₀` properties of parameters in `S` are preserved by the Mostowski collapse. -/
theorem pure_collapse_iff {P : (ℕ → ZFSet.{u}) → Prop} (hP : PureDelta0 P)
    {ρ : ℕ → ZFSet.{u}} (hρ : ∀ i, ρ i ∈ (S : Set ZFSet.{u})) :
    P (mostowskiCollapse (S : Set ZFSet.{u}) ∘ ρ) ↔ P ρ := by
  obtain ⟨φ, -, hφ⟩ := hP.exists_formula
  have hext := isExtensionalIn_elementarySubstructure S
  exact (hφ _ (isTransitiveClass_mostowskiCollapse_image (S : Set ZFSet.{u}))
      (mostowskiCollapse (S : Set ZFSet.{u}) ∘ ρ) (fun i => ⟨ρ i, hρ i, rfl⟩)).symm.trans
    ((realize_mostowskiCollapse_image hext φ ρ hρ).trans
      ((realize_elementarySubstructure_iff S φ ρ hρ).trans
        (hφ _ isTransitiveClass_univ ρ fun _ => trivial)))

/-- A set all of whose elements are in `S` and fixed by the collapse is fixed by the collapse. -/
theorem collapse_eq_self {x : ZFSet.{u}}
    (h : ∀ y ∈ x, y ∈ (S : Set ZFSet.{u}) ∧ mostowskiCollapse (S : Set ZFSet.{u}) y = y) :
    mostowskiCollapse (S : Set ZFSet.{u}) x = x := by
  ext z
  rw [mem_mostowskiCollapse]
  constructor
  · rintro ⟨y, -, hyx, rfl⟩
    rw [(h y hyx).2]
    exact hyx
  · intro hz
    exact ⟨z, (h z hz).1, hz, (h z hz).2⟩

variable {S}

/-- The collapse fixes the natural numbers, if they belong to `S`. -/
theorem collapse_zfNat (hnat : ∀ n, zfNat.{u} n ∈ (S : Set ZFSet.{u})) (n : ℕ) :
    mostowskiCollapse (S : Set ZFSet.{u}) (zfNat n) = zfNat n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    apply collapse_eq_self S
    intro y hy
    have hyω : y ∈ ZFSet.omega := isOrdinal_omega.isTransitive _ (zfNat_mem_omega n) hy
    obtain ⟨m, rfl⟩ := mem_omega_iff.mp hyω
    exact ⟨hnat m, ih m ((zfNat_mem_zfNat_iff m n).mp hy)⟩

/-- The collapse fixes every subset of `ω`, if the natural numbers belong to `S`. -/
theorem collapse_of_subset_omega (hnat : ∀ n, zfNat.{u} n ∈ (S : Set ZFSet.{u}))
    {x : ZFSet.{u}} (hx : x ⊆ ZFSet.omega) : mostowskiCollapse (S : Set ZFSet.{u}) x = x := by
  apply collapse_eq_self S
  intro y hy
  obtain ⟨m, rfl⟩ := mem_omega_iff.mp (hx hy)
  exact ⟨hnat m, collapse_zfNat hnat m⟩

/-- The collapse fixes `ω`. -/
theorem collapse_omega (hnat : ∀ n, zfNat.{u} n ∈ (S : Set ZFSet.{u})) :
    mostowskiCollapse (S : Set ZFSet.{u}) ZFSet.omega = ZFSet.omega :=
  collapse_of_subset_omega hnat (fun _ h => h)

/-- Pairs of elements of `S` are in `S`, and the collapse commutes with pairing. -/
theorem pair_mem_and_collapse {a b : ZFSet.{u}} (ha : a ∈ (S : Set ZFSet.{u}))
    (hb : b ∈ (S : Set ZFSet.{u})) :
    ZFSet.pair a b ∈ (S : Set ZFSet.{u}) ∧
      mostowskiCollapse (S : Set ZFSet.{u}) (ZFSet.pair a b) =
        ZFSet.pair (mostowskiCollapse (S : Set ZFSet.{u}) a)
          (mostowskiCollapse (S : Set ZFSet.{u}) b) := by
  let ρ : ℕ → ZFSet.{u} := envCons a (fun _ => b)
  have hρ : ∀ i, ρ i ∈ (S : Set ZFSet.{u}) := fun i => by
    cases i with
    | zero => exact ha
    | succ i => exact hb
  obtain ⟨z, hzS, hz⟩ := exists_mem_of_pure S (PureDelta0.isPair 1 2 0) hρ ⟨ZFSet.pair a b, rfl⟩
  have hz' : z = ZFSet.pair a b := hz
  subst hz'
  refine ⟨hzS, ?_⟩
  have hρ' : ∀ i, envCons (ZFSet.pair a b) ρ i ∈ (S : Set ZFSet.{u}) := fun i => by
    cases i with
    | zero => exact hzS
    | succ i => exact hρ i
  exact (pure_collapse_iff S (PureDelta0.isPair 1 2 0) hρ').mpr rfl

/-- Every countable set in `S` is a subset of `S` (if `ω` and the natural numbers are in `S`). -/
theorem subset_of_countable (hnat : ∀ n, zfNat.{u} n ∈ (S : Set ZFSet.{u}))
    (hω : ZFSet.omega ∈ (S : Set ZFSet.{u})) {q : ZFSet.{u}} (hq : q ∈ (S : Set ZFSet.{u}))
    (hc : Set.Countable {y : ZFSet.{u} | y ∈ q}) : ∀ y ∈ q, y ∈ (S : Set ZFSet.{u}) := by
  intro y₀ hy₀
  obtain ⟨e, he⟩ := hc.exists_eq_range ⟨y₀, hy₀⟩
  have hmem : ∀ y, y ∈ q ↔ ∃ k, e k = y := fun y => by
    have : y ∈ {y : ZFSet.{u} | y ∈ q} ↔ y ∈ Set.range e := by rw [he]
    simpa using this
  -- The enumeration as a set of pairs.
  let f : ZFSet.{u} := ZFSet.sep (fun p => ∃ k, p = ZFSet.pair (zfNat k) (e k))
    (ZFSet.prod ZFSet.omega q)
  have hf : ∀ n y, ZFSet.pair n y ∈ f ↔ ∃ k, n = zfNat k ∧ y = e k := fun n y => by
    simp only [f, ZFSet.mem_sep, ZFSet.pair_mem_prod, ZFSet.pair_inj]
    constructor
    · rintro ⟨-, k, h⟩
      exact ⟨k, h⟩
    · rintro ⟨k, rfl, rfl⟩
      exact ⟨⟨zfNat_mem_omega k, (hmem _).mpr ⟨k, rfl⟩⟩, k, rfl, rfl⟩
  -- The `Δ₀` property of `(f, q, ω)`: `f` enumerates `q` along `ω`.
  let Enum : (ℕ → ZFSet.{u}) → Prop := fun ρ =>
    (∀ y ∈ ρ 1, ∃ n ∈ ρ 2, ZFSet.pair n y ∈ ρ 0) ∧
      ∀ n ∈ ρ 2, ∀ y₁ ∈ ρ 1, ∀ y₂ ∈ ρ 1,
        ZFSet.pair n y₁ ∈ ρ 0 → ZFSet.pair n y₂ ∈ ρ 0 → y₁ = y₂
  have hEnum : PureDelta0 Enum :=
    ((PureDelta0.ball 1 (PureDelta0.bex 3 (PureDelta0.pair_mem 0 1 2))).and
      (PureDelta0.ball 2 (PureDelta0.ball 2 (PureDelta0.ball 3
        ((PureDelta0.pair_mem 2 1 3).imp ((PureDelta0.pair_mem 2 0 3).imp
          (PureDelta0.eq 1 0))))))).of_iff fun _ => Iff.rfl
  let ρ : ℕ → ZFSet.{u} := envCons q (fun _ => ZFSet.omega)
  have hρ : ∀ i, ρ i ∈ (S : Set ZFSet.{u}) := fun i => by
    cases i with
    | zero => exact hq
    | succ i => exact hω
  have hfEnum : Enum (envCons f ρ) := by
    refine ⟨fun y hy => ?_, fun n _ y₁ _ y₂ _ h₁ h₂ => ?_⟩
    · obtain ⟨k, rfl⟩ := (hmem y).mp hy
      exact ⟨zfNat k, zfNat_mem_omega k, (hf _ _).mpr ⟨k, rfl, rfl⟩⟩
    · obtain ⟨k₁, rfl, rfl⟩ := (hf _ _).mp h₁
      obtain ⟨k₂, hk, rfl⟩ := (hf _ _).mp h₂
      rw [zfNat_injective hk]
  obtain ⟨f', hf'S, hf'⟩ := exists_mem_of_pure S hEnum hρ ⟨f, hfEnum⟩
  obtain ⟨n, hn, hny⟩ := hf'.1 y₀ hy₀
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  -- Find a witness in `S` for `∃ y ∈ q, (k, y) ∈ f'`.
  let W : (ℕ → ZFSet.{u}) → Prop := fun ρ => ρ 0 ∈ ρ 1 ∧ ZFSet.pair (ρ 2) (ρ 0) ∈ ρ 3
  have hW : PureDelta0 W := ((PureDelta0.mem 0 1).and (PureDelta0.pair_mem 2 0 3)).of_iff
    fun _ => Iff.rfl
  let σ : ℕ → ZFSet.{u} := envCons q (envCons (zfNat k) (fun _ => f'))
  have hσ : ∀ i, σ i ∈ (S : Set ZFSet.{u}) := fun i => by
    rcases i with _ | _ | i
    · exact hq
    · exact hnat k
    · exact hf'S
  obtain ⟨y, hyS, hyq, hyf⟩ := exists_mem_of_pure S hW hσ ⟨y₀, hy₀, hny⟩
  have : y = y₀ := hf'.2 (zfNat k) hn y hyq y₀ hy₀ hyf hny
  rwa [this] at hyS

/-- A countable set of subsets of `ω` in `S` is fixed by the collapse. -/
theorem collapse_of_countable (hnat : ∀ n, zfNat.{u} n ∈ (S : Set ZFSet.{u}))
    (hω : ZFSet.omega ∈ (S : Set ZFSet.{u})) {q : ZFSet.{u}} (hq : q ∈ (S : Set ZFSet.{u}))
    (hc : Set.Countable {y : ZFSet.{u} | y ∈ q}) (hqω : ∀ y ∈ q, y ⊆ ZFSet.omega) :
    mostowskiCollapse (S : Set ZFSet.{u}) q = q :=
  collapse_eq_self S fun y hy =>
    ⟨subset_of_countable hnat hω hq hc y hy, collapse_of_subset_omega hnat (hqω y hy)⟩

/-- `{a, b}` is a member of the Kuratowski pair `(a, b)`. -/
theorem upair_mem_pair (a b : ZFSet.{u}) : ({a, b} : ZFSet.{u}) ∈ ZFSet.pair a b :=
  ZFSet.mem_pair.mpr (Or.inr rfl)

open TransitiveModel in
/-- **Generic union over an elementary collapse.**

Let `Q` be a set of countable sets of subsets of `ω` with a least element `q₀`, in which every
increasing sequence has an upper bound, and let `Task` be a property of subsets of `ω` such that
for every task `t` the conditions `q` with `(t, q) ∈ D` are cofinal in `(Q, ⊆)`. Then some
countable transitive model `N` contains the union `R` of a directed family `G ⊆ Q` with `q₀ ∈ G`
which meets every task of `N`. A prescribed countable set `E` of subsets of `ω` lies in `N`. -/
theorem exists_ctm_generic_union (Q D : ZFSet.{u}) (E : Set ZFSet.{u})
    (Task : ZFSet.{u} → Prop) (q₀ : ZFSet.{u})
    (hE : E.Countable) (hEω : ∀ e ∈ E, e ⊆ ZFSet.omega)
    (hQc : ∀ q ∈ Q, Set.Countable {y : ZFSet.{u} | y ∈ q})
    (hQω : ∀ q ∈ Q, ∀ y ∈ q, y ⊆ ZFSet.omega)
    (hq₀ : q₀ ∈ Q) (hq₀le : ∀ q ∈ Q, q₀ ⊆ q)
    (hQchain : ∀ g : ℕ → ZFSet.{u}, (∀ n, g n ∈ Q) → (∀ n, g n ⊆ g (n + 1)) →
      ∃ q ∈ Q, ∀ n, g n ⊆ q)
    (hTω : ∀ t, Task t → t ⊆ ZFSet.omega)
    (hD : ∀ t, Task t → ∀ q ∈ Q, ∃ q' ∈ Q, q ⊆ q' ∧ ZFSet.pair t q' ∈ D) :
    ∃ (N : CTM.{u}) (G : Set ZFSet.{u}),
      (∀ q ∈ G, q ∈ Q) ∧ q₀ ∈ G ∧
      (∀ q₁ ∈ G, ∀ q₂ ∈ G, ∃ q ∈ G, q₁ ⊆ q ∧ q₂ ⊆ q) ∧
      (∃ R ∈ N.carrier, ∀ x, x ∈ R ↔ ∃ q ∈ G, x ∈ q) ∧
      (∀ t, Task t → t ∈ N.carrier → ∃ q ∈ G, ZFSet.pair t q ∈ D) ∧
      (∀ e ∈ E, e ∈ N.carrier) := by
  classical
  -- The elementary substructure and its collapse.
  let s : Set ZFSet.{u} := ({Q, D, ZFSet.omega, q₀} ∪ Set.range zfNat.{u}) ∪ E
  have hs : s.Countable :=
    ((Set.toFinite ({Q, D, ZFSet.omega, q₀} : Set ZFSet.{u})).countable.union
      (Set.countable_range _)).union hE
  obtain ⟨S, hsS, hScount⟩ := exists_countable_elementarySubstructure_superset s hs
  have hQS : Q ∈ (S : Set ZFSet.{u}) := hsS (by simp [s])
  have hDS : D ∈ (S : Set ZFSet.{u}) := hsS (by simp [s])
  have hωS : ZFSet.omega ∈ (S : Set ZFSet.{u}) := hsS (by simp [s])
  have hq₀S : q₀ ∈ (S : Set ZFSet.{u}) := hsS (by simp [s])
  have hnat : ∀ n, zfNat.{u} n ∈ (S : Set ZFSet.{u}) := fun n => hsS (by simp [s])
  have hES : ∀ e ∈ E, e ∈ (S : Set ZFSet.{u}) := fun e he => hsS (by simp [s, he])
  have hext := isExtensionalIn_elementarySubstructure S
  let C : Set ZFSet.{u} := mostowskiCollapse (S : Set ZFSet.{u}) '' (S : Set ZFSet.{u})
  have hC : TransitiveModel C := transitiveModel_mostowskiCollapse_elementarySubstructure S
  let M₀ : CTM.{u} := ⟨C, hScount.image _⟩
  have hTrans : IsTransitiveClass C := TransitiveModel.trans
  have hNe : C.Nonempty := TransitiveModel.nonempty
  -- Conditions in `S` are fixed by the collapse.
  have fixQ : ∀ q ∈ Q, q ∈ (S : Set ZFSet.{u}) → mostowskiCollapse (S : Set ZFSet.{u}) q = q :=
    fun q hq hqS => collapse_of_countable hnat hωS hqS (hQc q hq) (hQω q hq)
  let P₀ : ZFSet.{u} := mostowskiCollapse (S : Set ZFSet.{u}) Q
  have memP : ∀ p, p ∈ P₀ ↔ p ∈ Q ∧ p ∈ (S : Set ZFSet.{u}) := fun p => by
    constructor
    · intro hp
      obtain ⟨q, hqS, hqQ, hqp⟩ := mem_mostowskiCollapse.mp hp
      rw [← hqp, fixQ q hqQ hqS]
      exact ⟨hqQ, hqS⟩
    · rintro ⟨hpQ, hpS⟩
      exact mem_mostowskiCollapse.mpr ⟨p, hpS, hpQ, fixQ p hpQ hpS⟩
  have hP₀C : P₀ ∈ C := ⟨Q, hQS, rfl⟩
  have hq₀P : q₀ ∈ P₀ := (memP q₀).mpr ⟨hq₀, hq₀S⟩
  have hq₀C : q₀ ∈ C := ⟨q₀, hq₀S, fixQ q₀ hq₀ hq₀S⟩
  -- The poset `(Q ∩ S, ⊇)` in `C`.
  let le₀ : ZFSet.{u} := ZFSet.pairSep (fun a b => b ⊆ a) P₀ P₀
  have hle : ∀ a b, ZFSet.pair a b ∈ le₀ ↔ a ∈ P₀ ∧ b ∈ P₀ ∧ b ⊆ a := fun a b => by
    rw [ZFSet.mem_pairSep]
    constructor
    · rintro ⟨a', ha', b', hb', heq, hsub⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
      exact ⟨ha', hb', hsub⟩
    · rintro ⟨ha, hb, hsub⟩
      exact ⟨a, ha, b, hb, rfl, hsub⟩
  have hleC : le₀ ∈ C :=
    pairSep_mem (M := C) (P := fun a b => b ⊆ a) (Delta0Pred.subset hTrans hNe 1 0).toDefinable
      hP₀C hP₀C
  let poset : ForcingPoset M₀.carrier :=
    { P := P₀
      le := le₀
      one := q₀
      P_mem := hP₀C
      le_mem := hleC
      one_mem := hq₀C
      one_mem_P := hq₀P
      le_subset := by
        intro z hz
        obtain ⟨a, ha, b, hb, rfl, -⟩ := ZFSet.mem_pairSep.mp hz
        exact ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩
      le_refl := fun p hp => (hle p p).mpr ⟨hp, hp, fun _ h => h⟩
      le_trans := by
        intro p q r h₁ h₂
        obtain ⟨hp, -, hqp⟩ := (hle p q).mp h₁
        obtain ⟨-, hr, hrq⟩ := (hle q r).mp h₂
        exact (hle p r).mpr ⟨hp, hr, fun _ h => hqp (hrq h)⟩
      le_one := fun p hp => (hle p q₀).mpr ⟨hp, hq₀P, hq₀le p ((memP p).mp hp).1⟩ }
  have hLe : ∀ a b, poset.Le a b ↔ a ∈ P₀ ∧ b ∈ P₀ ∧ b ⊆ a := hle
  -- The poset is σ-closed.
  have hclosed : IsSigmaClosed M₀.carrier poset := by
    intro sM hsM hfun hdesc
    obtain ⟨s', hs'S, rfl⟩ := hsM
    let ρf : ℕ → ZFSet.{u} := envCons ZFSet.omega (envCons Q (fun _ => s'))
    have hρf : ∀ i, ρf i ∈ (S : Set ZFSet.{u}) := fun i => by
      rcases i with _ | _ | i
      · exact hωS
      · exact hQS
      · exact hs'S
    have hfunV : ZFSet.IsFunc ZFSet.omega Q s' := by
      refine (pure_collapse_iff S (PureDelta0.isFunc 0 1 2) hρf).mp ?_
      change ZFSet.IsFunc (mostowskiCollapse (S : Set ZFSet.{u}) ZFSet.omega) P₀
        (mostowskiCollapse (S : Set ZFSet.{u}) s')
      rw [collapse_omega hnat]
      exact hfun
    have key : ∀ k : ℕ, ∃ w, w ∈ Q ∧ w ∈ (S : Set ZFSet.{u}) ∧ ZFSet.pair (zfNat k) w ∈ s' ∧
        apply (mostowskiCollapse (S : Set ZFSet.{u}) s') (zfNat k) = w := by
      intro k
      obtain ⟨w, hw, hwu⟩ := hfunV.2 (zfNat k) (zfNat_mem_omega k)
      have hwQ : w ∈ Q := (ZFSet.pair_mem_prod.mp (hfunV.1 hw)).2
      let ρw : ℕ → ZFSet.{u} := envCons (zfNat k) (fun _ => s')
      have hρw : ∀ i, ρw i ∈ (S : Set ZFSet.{u}) := fun i => by
        cases i with
        | zero => exact hnat k
        | succ i => exact hs'S
      obtain ⟨w', hw'S, hw'⟩ := exists_mem_of_pure S (PureDelta0.pair_mem 1 0 2) hρw ⟨w, hw⟩
      have hww' : w' = w := hwu w' hw'
      rw [hww'] at hw'S
      refine ⟨w, hwQ, hw'S, hw, ?_⟩
      have hpS := pair_mem_and_collapse (hnat k) hw'S
      have hmem : mostowskiCollapse (S : Set ZFSet.{u}) (ZFSet.pair (zfNat k) w) ∈
          mostowskiCollapse (S : Set ZFSet.{u}) s' :=
        (mostowskiCollapse_mem_iff hext hpS.1).mpr hw
      rw [hpS.2, collapse_zfNat hnat k, fixQ w hwQ hw'S] at hmem
      exact apply_eq_of_mem (isFunction_of_isFunc hfun) hmem
    choose b hbQ hbS hbs' hbapp using key
    have hbP : ∀ n, b n ∈ P₀ := fun n => (memP (b n)).mpr ⟨hbQ n, hbS n⟩
    have hchain : ∀ n, b n ⊆ b (n + 1) := fun n => by
      have h := hdesc n
      rw [hbapp, hbapp] at h
      exact ((hLe _ _).mp h).2.2
    obtain ⟨u₀, hu₀Q, hu₀⟩ := hQchain b hbQ hchain
    -- A bound in `S`.
    let U : (ℕ → ZFSet.{u}) → Prop := fun ρ => ρ 0 ∈ ρ 1 ∧
      ∀ p ∈ ρ 2, ∀ x ∈ p, ∀ n ∈ x, ∀ y ∈ x, p = ZFSet.pair n y → y ⊆ ρ 0
    have hU : PureDelta0 U :=
      ((PureDelta0.mem 0 1).and (PureDelta0.ball 2 (PureDelta0.ball 0 (PureDelta0.ball 0
        (PureDelta0.ball 1 ((PureDelta0.isPair 1 0 3).imp (PureDelta0.subset 0 4))))))).of_iff
        fun _ => Iff.rfl
    let ρu : ℕ → ZFSet.{u} := envCons Q (fun _ => s')
    have hρu : ∀ i, ρu i ∈ (S : Set ZFSet.{u}) := fun i => by
      cases i with
      | zero => exact hQS
      | succ i => exact hs'S
    have hu₀U : U (envCons u₀ ρu) := by
      refine ⟨hu₀Q, fun p hp x _ n _ y _ hpeq => ?_⟩
      subst hpeq
      have hn : n ∈ ZFSet.omega := (ZFSet.pair_mem_prod.mp (hfunV.1 hp)).1
      obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
      obtain ⟨w, -, hwu⟩ := hfunV.2 (zfNat k) (zfNat_mem_omega k)
      have hy : y = b k := (hwu y hp).trans (hwu (b k) (hbs' k)).symm
      rw [hy]
      exact hu₀ k
    obtain ⟨u₁, hu₁S, hu₁Q, hu₁⟩ := exists_mem_of_pure S hU hρu ⟨u₀, hu₀U⟩
    have hbu₁ : ∀ k, b k ⊆ u₁ := fun k =>
      hu₁ _ (hbs' k) _ (upair_mem_pair _ _) _ (ZFSet.mem_pair.mpr (Or.inl rfl)) _
        (ZFSet.mem_pair.mpr (Or.inr rfl)) rfl
    have hu₁P : u₁ ∈ P₀ := (memP u₁).mpr ⟨hu₁Q, hu₁S⟩
    refine ⟨u₁, hu₁P, fun n => ?_⟩
    rw [hbapp]
    exact (hLe _ _).mpr ⟨hu₁P, hbP n, hbu₁ n⟩
  -- A generic filter and the extension.
  obtain ⟨G, hG, -⟩ := exists_generic M₀ poset hq₀P
  let N : CTM.{u} := M₀.extend poset hG
  have hGP : ∀ q ∈ G, q ∈ P₀ := fun q hq => hG.subset hq
  refine ⟨N, G, fun q hq => ((memP q).mp (hGP q hq)).1, hG.one_mem, ?_, ?_, ?_, ?_⟩
  · intro q₁ hq₁ q₂ hq₂
    obtain ⟨r, hr, hr₁, hr₂⟩ := hG.directed hq₁ hq₂
    exact ⟨r, hr, ((hLe _ _).mp hr₁).2.2, ((hLe _ _).mp hr₂).2.2⟩
  · refine ⟨ZFSet.sUnion (genericSet poset G),
      TransitiveModel.sUnion_mem (M := N.carrier)
        (genericSet_mem_genericExtension poset hG.toIsFilter), fun x => ?_⟩
    rw [ZFSet.mem_sUnion]
    constructor
    · rintro ⟨q, hq, hxq⟩
      exact ⟨q, (mem_genericSet hG.subset).mp hq, hxq⟩
    · rintro ⟨q, hq, hxq⟩
      exact ⟨q, (mem_genericSet hG.subset).mpr hq, hxq⟩
  · intro t ht htN
    have htω := hTω t ht
    -- No new reals: `t ∈ C`.
    have htC : t ∈ C := by
      have hpw := sigmaClosed_powersetIn_omega_eq M₀ poset hclosed hG
      have h1 : t ∈ TransitiveModel.powersetIn (M₀.extend poset hG).carrier ZFSet.omega :=
        (TransitiveModel.mem_powersetIn (M := (M₀.extend poset hG).carrier)
          TransitiveModel.omega_mem).mpr ⟨htN, htω⟩
      rw [hpw] at h1
      exact ((TransitiveModel.mem_powersetIn (M := M₀.carrier) TransitiveModel.omega_mem).mp
        h1).1
    -- `t ∈ S`, fixed by the collapse.
    have htS : t ∈ (S : Set ZFSet.{u}) := by
      obtain ⟨t', ht'S, ht't⟩ := id htC
      let ρt : ℕ → ZFSet.{u} := envCons t' (fun _ => ZFSet.omega)
      have hρt : ∀ i, ρt i ∈ (S : Set ZFSet.{u}) := fun i => by
        cases i with
        | zero => exact ht'S
        | succ i => exact hωS
      have ht'ω : t' ⊆ ZFSet.omega := by
        refine (pure_collapse_iff S (PureDelta0.subset 0 1) hρt).mp ?_
        change mostowskiCollapse (S : Set ZFSet.{u}) t' ⊆
          mostowskiCollapse (S : Set ZFSet.{u}) ZFSet.omega
        rw [ht't, collapse_omega hnat]
        exact htω
      rw [← ht't, collapse_of_subset_omega hnat ht'ω]
      exact ht'S
    have hπt : mostowskiCollapse (S : Set ZFSet.{u}) t = t := collapse_of_subset_omega hnat htω
    have memD : ∀ q ∈ Q, q ∈ (S : Set ZFSet.{u}) →
        (ZFSet.pair t q ∈ mostowskiCollapse (S : Set ZFSet.{u}) D ↔ ZFSet.pair t q ∈ D) := by
      intro q hqQ hqS
      have hpS := pair_mem_and_collapse htS hqS
      have h1 := mostowskiCollapse_mem_iff hext (y := D) hpS.1
      rw [hpS.2, hπt, fixQ q hqQ hqS] at h1
      exact h1
    -- The dense set of conditions meeting the task, in `C`.
    let Dt : ZFSet.{u} := ZFSet.sep
      (fun q => ZFSet.pair t q ∈ mostowskiCollapse (S : Set ZFSet.{u}) D) P₀
    have hπDC : mostowskiCollapse (S : Set ZFSet.{u}) D ∈ C := ⟨D, hDS, rfl⟩
    have hDtC : Dt ∈ C :=
      TransitiveModel.sep_mem_of_definable
        (P := fun q => ZFSet.pair t q ∈ mostowskiCollapse (S : Set ZFSet.{u}) D)
        ((Delta0Pred.pair_mem_const hTrans hNe hπDC 0 1).spec htC).toDefinable hP₀C
    have hdense : poset.IsDense Dt := by
      intro p hp
      obtain ⟨hpQ, hpS⟩ := (memP p).mp hp
      obtain ⟨q', hq'Q, hpq', hq'D⟩ := hD t ht p hpQ
      let V : (ℕ → ZFSet.{u}) → Prop := fun ρ =>
        ρ 0 ∈ ρ 1 ∧ ρ 2 ⊆ ρ 0 ∧ ZFSet.pair (ρ 3) (ρ 0) ∈ ρ 4
      have hV : PureDelta0 V :=
        ((PureDelta0.mem 0 1).and ((PureDelta0.subset 2 0).and
          (PureDelta0.pair_mem 3 0 4))).of_iff fun _ => Iff.rfl
      let ρv : ℕ → ZFSet.{u} := envCons Q (envCons p (envCons t (fun _ => D)))
      have hρv : ∀ i, ρv i ∈ (S : Set ZFSet.{u}) := fun i => by
        rcases i with _ | _ | _ | i
        · exact hQS
        · exact hpS
        · exact htS
        · exact hDS
      obtain ⟨q, hqS, hqQ, hpq, hqD⟩ := exists_mem_of_pure S hV hρv ⟨q', hq'Q, hpq', hq'D⟩
      have hqP : q ∈ P₀ := (memP q).mpr ⟨hqQ, hqS⟩
      exact ⟨q, ZFSet.mem_sep.mpr ⟨hqP, (memD q hqQ hqS).mpr hqD⟩,
        (hLe q p).mpr ⟨hqP, hp, hpq⟩⟩
    obtain ⟨q, hqG, hqDt⟩ := hG.meets_dense Dt hDtC hdense
    obtain ⟨hqP, hqD⟩ := ZFSet.mem_sep.mp hqDt
    obtain ⟨hqQ, hqS⟩ := (memP q).mp hqP
    exact ⟨q, hqG, (memD q hqQ hqS).mp hqD⟩
  · intro e he
    have hπe : mostowskiCollapse (S : Set ZFSet.{u}) e = e :=
      collapse_of_subset_omega hnat (hEω e he)
    have heC : e ∈ C := ⟨e, hES e he, hπe⟩
    exact subset_genericExtension poset hG.one_mem heC

end ForcingToolkit.CTM.Collapse
