import E1154.CTM.TailCodeW
import E1154.CTM.TailEvalWCore

/-!
# The canonical evaluation of ground tables (WP3b, for `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 step 4): for a condition `q` in table form
(`ValidW`, `TailValid.lean`), the tail tables built from the raw data of its ground tables
(`rawW`, `TailCodeW.lean`) give, along the generic history, exactly the trees of `q`, and the
bits tables read the name of the real.

* `rawW_ok`: the raw data of a condition in table form satisfy `TailRawD.Ok` (ordinals, the
  least coordinate `θ`, injective activation heights, finite tree tables), given finite bits
  tables;
* `wBent_finite`: the bits tables of a condition give finitely many bit entries per digit;
* `coordTree_rawW` (**CE1**): at a tail coordinate `ξ`, for a `P_ξ`-generic `K` through
  `restrict q ξ`, with the frozen requirements read from `K` and a history whose branches at the
  tail coordinates below `ξ` are the generic ones, the tree of the tail tables at `ξ` is the
  tree of `q` at `ξ` evaluated by `K`;
* `digit_rawW`: for a `P_β`-generic `G'` through `q` and a condition `q₀` whose bits tables are
  `BT`, the raw bits reading of `BT` gives digit `j` as `1` iff `(j, 1)` lies in the evaluation
  of the name `τ`.

The combinatorial part is `TailEvalWCore.lean`; here the table entries are the members of the
domains of the ground tables, `OnBranch` is the branch notion, and the generic branches pass
through one node of each height (`TailCone.exists_through`).

Search record (26 Dec 2026): `TailValid` (`ValidW`, `TreeTab`, `BitsTab`), WP2's `TailRound`
(`ReadsBy`, `IsTable`, `OnBranch`, `Activated`, `stemNormOn_st`), `TailRoundExists`
(`heightLe_zfNat`), `TailCone` (`coord_le_trees`, `exists_through`), `TailCodeW` (`rawW`),
`TailEvalWCore`, topology-by-example (`mem_csIterP`, `csIter_isOrdinal`,
`csIter_subset_kappa`, `dom_restrict`, `apply_mem_codomain`, `mem_st`, `en_mem_st`, `nt_zfNat`,
`zfNat_nt`). New: everything below.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel FilterMiller

/-! ### Small facts -/

/-- The number of the code of a node. -/
theorem nt_en (s : List ℕ) : nt (en s : ZFSet.{u}) = Encodable.encode s := nt_zfNat _

theorem wLv_eq {LT : ZFSet.{u}} {pre : ℕ → ZFSet.{u}} {e : ZFSet.{u} → ℕ} {ξ : ZFSet.{u}}
    (h : pre (e ξ) = ξ) : wLv LT pre (e ξ) = nt (apply LT ξ) := by
  unfold wLv
  rw [h]

/-- The code of a coordinate of `q` is a tail code iff the coordinate is at least `θ`. -/
theorem mem_wR_iff {θ q : ZFSet.{u}} {e : ZFSet.{u} → ℕ} (he : Set.InjOn e (dom q))
    {η : ZFSet.{u}} (hη : η ∈ dom q) : e η ∈ wR θ q e ↔ θ ⊆ η := by
  constructor
  · rintro ⟨η', ⟨hη'q, hθη'⟩, heq⟩
    rwa [he hη hη'q heq]
  · intro h
    exact ⟨η, ⟨hη, h⟩, rfl⟩

theorem reqSet_finite (e : ZFSet.{u} → ℕ) {F : ZFSet.{u}} (hF : F.toSet.Finite) (f : ZFSet.{u}) :
    (reqSet e F f).Finite :=
  finite_pairSet (PF := fun η => η ∈ F) hF e (fun η => nt (apply f η))

variable (M : CTM.{u}) {β : ZFSet.{u}} (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

theorem isOrdinal_of_mem_dom {q η : ZFSet.{u}} (hq : q ∈ (csIterPoset M (iterSpec M) hβ).P)
    (hη : η ∈ dom q) : η.IsOrdinal :=
  (csIter_isOrdinal (iterSpec M) hβ).mem (((mem_csIterP (iterSpec M) hβ).mp hq).2.2.1 hη)

theorem mem_aleph2In_of_mem_dom {q η : ZFSet.{u}} (hq : q ∈ (csIterPoset M (iterSpec M) hβ).P)
    (hη : η ∈ dom q) : η ∈ aleph2In M.carrier :=
  csIter_subset_kappa (iterSpec M) hβ (((mem_csIterP (iterSpec M) hβ).mp hq).2.2.1 hη)

/-! ### Finiteness and the conditions on the raw data -/

/-- The tree tables of a condition in table form have finitely many entries. -/
theorem wAent_finite {θ q TT : ZFSet.{u}} {e : ZFSet.{u} → ℕ} (he : Set.InjOn e (dom q))
    (hTT : ∀ ξ, IsTailOf θ q ξ → ∀ h ∈ ZFSet.omega.{u}, ZFSet.pair ξ h ∈ dom TT ∧
      ∃ F tab, apply TT (ZFSet.pair ξ h) = ZFSet.pair F tab ∧ TreeTab M q ξ h F tab)
    (c h : ℕ) : {n | Nat.pair (Nat.pair c h) n ∈ wAent θ q TT e}.Finite := by
  by_cases hc : ∃ ξ, IsTailOf θ q ξ ∧ c = e ξ
  · obtain ⟨ξ, hξ, rfl⟩ := hc
    obtain ⟨-, F, tab, hFt, -, -, _, -, hRB⟩ := hTT ξ hξ (zfNat h) (zfNat_mem_omega h)
    obtain ⟨⟨-, -, hfin, -⟩, -⟩ := hRB
    refine (finite_codes hfin (reqSet e F)).subset ?_
    rintro n ⟨ξ', hξ', h', F', tab', hFt', f, hf, n', hn', hm⟩
    obtain ⟨h1, rfl⟩ := Nat.pair_eq_pair.mp hm
    obtain ⟨h2, rfl⟩ := Nat.pair_eq_pair.mp h1
    obtain rfl : ξ = ξ' := he hξ.1 hξ'.1 h2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hFt.symm.trans hFt')
    exact ⟨f, hf, hn'⟩
  · refine Set.finite_empty.subset ?_
    rintro n ⟨ξ', hξ', h', F', tab', hFt', f, hf, n', hn', hm⟩
    exact absurd ⟨ξ', hξ', (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp hm).1).1⟩ hc

/-- **The bits tables give finitely many bit entries per digit.** -/
theorem wBent_finite {τ q₀ BT : ZFSet.{u}} (e : ZFSet.{u} → ℕ)
    (hbt : ∀ j ∈ ZFSet.omega.{u}, j ∈ dom BT ∧
      ∃ F tab, apply BT j = ZFSet.pair F tab ∧ BitsTab M hβ τ q₀ j F tab) (j : ℕ) :
    {n | Nat.pair j n ∈ wBent BT e}.Finite := by
  obtain ⟨-, F, tab, hFt, -, -, hRB⟩ := hbt (zfNat j) (zfNat_mem_omega j)
  obtain ⟨⟨-, -, hfin, -⟩, -⟩ := hRB
  refine (finite_codes hfin (reqSet e F)).subset ?_
  rintro n ⟨j', F', tab', hFt', f, hf, n', hn', hm⟩
  obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hm
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hFt.symm.trans hFt')
  exact ⟨f, hf, hn'⟩

/-- **The raw data of a condition in table form are a frozen tail system**, given finite bits
tables. -/
theorem rawW_ok {τ θ q TT BT LT : ZFSet.{u}} (hv : ValidW M hβ τ θ q TT BT LT)
    {e : ZFSet.{u} → ℕ} {pre : ℕ → ZFSet.{u}} (he : Set.InjOn e (dom q))
    (hpre : ∀ ξ ∈ dom q, pre (e ξ) = ξ) {Bfz Bent Bbit : Set ℕ}
    (hB : ∀ j, {n | Nat.pair j n ∈ Bent}.Finite) :
    (rawW θ q TT LT e pre Bfz Bent Bbit).Ok := by
  obtain ⟨hqP, hθ, -, -, -, -, -, -, hTT, -, hLT, hLTi⟩ := hv
  have hord : ∀ η ∈ dom q, η.IsOrdinal := fun η hη => isOrdinal_of_mem_dom M hβ hqP hη
  refine ⟨⟨θ, ⟨hθ, fun _ h => h⟩, rfl⟩, ?_, ?_, ?_, ?_, wAent_finite M he hTT, hB⟩
  · rintro c ⟨ξ, hξ, rfl⟩
    show (pre (e ξ)).IsOrdinal
    rw [hpre ξ hξ.1]
    exact hord ξ hξ.1
  · rintro c₁ ⟨ξ₁, h₁, rfl⟩ c₂ ⟨ξ₂, h₂, rfl⟩ h
    have h' : pre (e ξ₁) = pre (e ξ₂) := h
    rw [hpre ξ₁ h₁.1, hpre ξ₂ h₂.1] at h'
    rw [h']
  · rintro c ⟨ξ, hξ, rfl⟩
    show pre (e θ) = pre (e ξ) ∨ pre (e θ) ∈ pre (e ξ)
    rw [hpre θ hθ, hpre ξ hξ.1]
    exact eq_or_mem_of_subset (hord θ hθ) (hord ξ hξ.1) hξ.2
  · rintro c₁ ⟨ξ₁, h₁, rfl⟩ c₂ ⟨ξ₂, h₂, rfl⟩ h
    have h' : wLv LT pre (e ξ₁) = wLv LT pre (e ξ₂) := h
    rw [wLv_eq (hpre ξ₁ h₁.1), wLv_eq (hpre ξ₂ h₂.1)] at h'
    have hω₁ := (hLT ξ₁ h₁).2.1
    have hω₂ := (hLT ξ₂ h₂).2.1
    have hap : apply LT ξ₁ = apply LT ξ₂ :=
      (zfNat_nt hω₁).symm.trans ((congrArg zfNat h').trans (zfNat_nt hω₂))
    rw [hLTi ξ₁ ξ₂ h₁ h₂ hap]

/-! ### The trees (CE1) -/

/-- **CE1: the canonical evaluation of the tree tables.** At a tail coordinate `ξ` of a
condition `q` in table form, along a history whose branches at the tail coordinates below `ξ`
are the generic branches of a `P_ξ`-generic `K` through `restrict q ξ`, with the frozen
requirements read from `K`, the tail tables of the raw data give the tree of `q` at `ξ`. -/
theorem coordTree_rawW {τ θ q TT BT LT : ZFSet.{u}} (hv : ValidW M hβ τ θ q TT BT LT)
    {e : ZFSet.{u} → ℕ} {pre : ℕ → ZFSet.{u}} (he : Set.InjOn e (dom q))
    (hpre : ∀ ξ ∈ dom q, pre (e ξ) = ξ) {Bfz Bent Bbit : Set ℕ}
    (hok : (rawW θ q TT LT e pre Bfz Bent Bbit).Ok)
    {ξ : ZFSet.{u}} (hξt : IsTailOf θ q ξ) (hξ : ξ ∈ aleph2In M.carrier)
    {K : Set ZFSet.{u}} (hK : IsGeneric (PreP M hξ) K) (hqK : restrict q ξ ∈ K)
    (hfz : ∀ η ∈ dom q, η ∈ θ → ∀ s : List ℕ, Nat.pair (e η) (Encodable.encode s) ∈ Bfz ↔
      ∃ hη : η ∈ aleph2In M.carrier, ∃ r ∈ K, ThroughC M hη r (en s))
    (y : Path (rawW θ q TT LT e pre Bfz Bent Bbit).Ix)
    (hy : ∀ η (hη : IsTailOf θ q η), η ∈ ξ → ∀ s : List ℕ,
      (∃ hη' : η ∈ aleph2In M.carrier, ∃ r ∈ K, ThroughC M hη' r (en s)) →
        branchNode fcode y ⟨e η, η, hη, rfl⟩ s.length = s) :
    coordTree fcode (TailRawD.T hok) ⟨e ξ, ξ, hξt, rfl⟩ y = {t | en t ∈ val K (apply q ξ)} := by
  obtain ⟨hqP, hθ, -, -, -, -, -, -, hTT, -, hLT, -⟩ := hv
  -- the tree of `q` at `ξ`
  obtain ⟨U, -, hUc, -, hUe, -, -⟩ :=
    coord_le_trees M hβ (ForcingPoset.Le.refl hqP) hξ hξt.1 hK hqK
  have hset : {t : List ℕ | en t ∈ val K (apply q ξ)} = U := by
    ext t
    show en t ∈ val K (apply q ξ) ↔ t ∈ U
    rw [hUe, en_mem_st]
  rw [hset]
  have hU : (paperNorm fcode fcode_injective).IsTree U := hUc.1
  -- the activation at `ξ`
  obtain ⟨-, hLω, _, hact⟩ := hLT ξ hξt
  have hsn : StemNormOn (st U : ZFSet.{u}) (en (nt (apply LT ξ))) := by
    have h1 := hact.2.2 K hK hqK
    rw [hUe, ← zfNat_nt hLω] at h1
    exact h1
  obtain ⟨huniq, hnorm⟩ := (stemNormOn_st U (nt (apply LT ξ))).mp hsn
  have hLv : (rawW θ q TT LT e pre Bfz Bent Bbit).Lv
      ((rawW θ q TT LT e pre Bfz Bent Bbit).ιE ⟨e ξ, ξ, hξt, rfl⟩) = nt (apply LT ξ) :=
    wLv_eq (hpre ξ hξt.1)
  refine coordTree_T_of _ hok _ y U hU ?_ ?_ fun k t ht => ?_
  · rw [hLv]
    exact huniq
  · rw [hLv]
    exact hnorm
  -- the table at `(ξ, k + 1)`
  obtain ⟨-, F, tab, hFt, hF, hFfin, _, hFξ, hRB⟩ :=
    hTT ξ hξt (zfNat (k + 1)) (zfNat_mem_omega _)
  obtain ⟨⟨-, -, -, htabF⟩, hRK⟩ := hRB
  obtain ⟨hex, hcor⟩ := hRK K hK hqK
  refine unionVal_rawCanon_of_table _ hok _ y k {f | f ∈ dom tab} (reqSet e F)
    (fun f t => en t ∈ apply tab f) (OnBranch M K F) U ?_ ?_ ?_
    (fun f _ => reqSet_finite e hFfin f) hex ?_ (fullNodes_of_isTree hU) t ht
  · rintro n ⟨f, hf, hn⟩
    exact ⟨ξ, hξt, k + 1, F, tab, hFt, f, hf, n, hn, rfl⟩
  · intro n t'
    constructor
    · rintro ⟨ξ₁, hξ₁, h₁, F₁, tab₁, hFt₁, f, hf, n₁, hn₁, t₁, ht₁, hm⟩
      obtain ⟨h2, h3⟩ := Nat.pair_eq_pair.mp hm
      obtain ⟨h4, rfl⟩ := Nat.pair_eq_pair.mp h2
      obtain ⟨h5, rfl⟩ := Nat.pair_eq_pair.mp h4
      obtain rfl : t' = t₁ := Encodable.encode_injective h3
      obtain rfl : ξ = ξ₁ := he hξt.1 hξ₁.1 h5
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hFt.symm.trans hFt₁)
      exact ⟨f, hf, hn₁, ht₁⟩
    · rintro ⟨f, hf, hn, ht'⟩
      exact ⟨ξ, hξt, k + 1, F, tab, hFt, f, hf, n, hn, t', ht', rfl⟩
  · intro f hf n hn
    refine rawSat_iff_forall _ _ _ hn _ fun η hηF => ?_
    obtain ⟨s, -, hs⟩ := mem_st.mp (apply_mem_codomain (htabF f hf) hηF)
    rw [hs, nt_en]
    have hηq : η ∈ dom q := hF hηF
    have hηξ : η ∈ ξ := hFξ hηF
    refine TailRawD.req_lt_iff hok (fun hc => ⟨?_, ?_⟩) fun hc => ?_
    · show pre (e η) ∈ pre (e ξ)
      rw [hpre η hηq, hpre ξ hξt.1]
      exact hηξ
    · have hθη := (mem_wR_iff he hηq).mp hc
      have hηa : η ∈ aleph2In M.carrier := isOrdinal_aleph2In.isTransitive _ hξ hηξ
      have hηd : η ∈ dom (restrict q ξ) := by
        rw [dom_restrict]
        exact ZFSet.mem_inter.mpr ⟨hηq, hηξ⟩
      refine branch_iff_of_exists
        (fun s => ∃ hη : η ∈ aleph2In M.carrier, ∃ r ∈ K, ThroughC M hη r (en s))
        (fun ℓ => ?_) (hy η ⟨hηq, hθη⟩ hηξ) s
      obtain ⟨s', hsl, -, r, hr, hth⟩ :=
        exists_through M (ZFSet.mem_insert_of_mem _ hξ) hK hqK hηa hηd ℓ
      exact ⟨s', hsl, hηa, r, hr, hth⟩
    · have hηθ : η ∈ θ := mem_of_not_subset (isOrdinal_of_mem_dom M hβ hqP hθ)
        (isOrdinal_of_mem_dom M hβ hqP hηq) fun h => hc ((mem_wR_iff he hηq).mpr h)
      exact hfz η hηq hηθ s
  · intro f hf hOn t' ht' htf
    have h1 := hcor f hf hOn (en t')
      ((heightLe_zfNat (k + 1) t').mpr ⟨(mem_fullNodes_iff t').mp htf, ht'⟩)
    rw [hUe, en_mem_st] at h1
    exact h1.symm

/-! ### The bits -/

/-- **The bits reading.** For a `P_β`-generic `G'` through `q` and through a condition `q₀`
whose bits tables are `BT` (with `dom q₀ ⊆ dom q`), with the frozen requirements read from `G'`
and a history whose branches at the tail coordinates of `q` are the generic ones, digit `j` of
the raw bits reading of `BT` is `1` iff `(j, 1)` lies in the evaluation of `τ`. -/
theorem digit_rawW {τ θ q TT LT q₀ BT : ZFSet.{u}}
    (hbt : ∀ j ∈ ZFSet.omega.{u}, j ∈ dom BT ∧
      ∃ F tab, apply BT j = ZFSet.pair F tab ∧ BitsTab M hβ τ q₀ j F tab)
    (hθ : θ ∈ dom q) (hq₀q : dom q₀ ⊆ dom q)
    {e : ZFSet.{u} → ℕ} {pre : ℕ → ZFSet.{u}} (he : Set.InjOn e (dom q)) {Bfz Bent Bbit : Set ℕ}
    (hB : ∀ j, {n | Nat.pair j n ∈ wBent BT e}.Finite)
    {G' : Set ZFSet.{u}} (hG' : IsGeneric (csIterPoset M (iterSpec M) hβ) G')
    (hq₀G : q₀ ∈ G') (hqG : q ∈ G')
    (hfun : ∀ k b b', ZFSet.pair k b ∈ val G' τ → ZFSet.pair k b' ∈ val G' τ → b = b')
    (hfz : ∀ η ∈ dom q, η ∈ θ → ∀ s : List ℕ, Nat.pair (e η) (Encodable.encode s) ∈ Bfz ↔
      ∃ hη : η ∈ aleph2In M.carrier, ∃ r ∈ G', ThroughC M hη r (en s))
    (y : Path (rawW θ q TT LT e pre Bfz Bent Bbit).Ix)
    (hy : ∀ η (hη : IsTailOf θ q η) (s : List ℕ),
      (∃ hη' : η ∈ aleph2In M.carrier, ∃ r ∈ G', ThroughC M hη' r (en s)) →
        branchNode fcode y ⟨e η, η, hη, rfl⟩ s.length = s) (j : ℕ) :
    (bitsReading (rawBits (rawW θ q TT LT e pre Bfz Bent Bbit).ιE (wBent BT e) (wBbit BT e) Bfz
      hB)).digit j y = true ↔ ZFSet.pair (zfNat j) (zfNat 1) ∈ val G' τ := by
  have hqP : q ∈ (csIterPoset M (iterSpec M) hβ).P := hG'.subset hqG
  obtain ⟨-, F, tab, hFt, hF, hFfin, hRB⟩ := hbt (zfNat j) (zfNat_mem_omega j)
  obtain ⟨⟨-, -, -, htabF⟩, hRG⟩ := hRB
  obtain ⟨hex, hcor⟩ := hRG G' hG' hq₀G
  refine digit_rawBits_of_table _ _ _ _ hB j y {f | f ∈ dom tab} (reqSet e F)
    (fun f => apply (apply tab f) (zfNat j) = zfNat 1) (OnBranch M G' F) _ ?_ ?_ ?_
    (fun f _ => reqSet_finite e hFfin f) hex ?_
  · rintro n ⟨f, hf, hn⟩
    exact ⟨j, F, tab, hFt, f, hf, n, hn, rfl⟩
  · intro n
    constructor
    · rintro ⟨j₁, F₁, tab₁, hFt₁, f, hf, n₁, hn₁, k, -, hbit, hm⟩
      obtain ⟨h2, h3⟩ := Nat.pair_eq_pair.mp hm
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp h2
      obtain ⟨rfl, -⟩ := Nat.pair_eq_pair.mp h3
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hFt.symm.trans hFt₁)
      exact ⟨f, hf, hn₁, hbit⟩
    · rintro ⟨f, hf, hn, hbit⟩
      exact ⟨j, F, tab, hFt, f, hf, n, hn, j, le_rfl, hbit, rfl⟩
  · intro f hf n hn
    refine rawSatAll_iff_forall _ _ _ hn _ fun η hηF => ?_
    obtain ⟨s, -, hs⟩ := mem_st.mp (apply_mem_codomain (htabF f hf) hηF)
    rw [hs, nt_en]
    have hηq : η ∈ dom q := hq₀q (hF hηF)
    refine TailRawD.req_iff (fun hc => ?_) fun hc => ?_
    · have hθη := (mem_wR_iff he hηq).mp hc
      have hηa := mem_aleph2In_of_mem_dom M hβ hqP hηq
      refine branch_iff_of_exists
        (fun s => ∃ hη : η ∈ aleph2In M.carrier, ∃ r ∈ G', ThroughC M hη r (en s))
        (fun ℓ => ?_) (hy η ⟨hηq, hθη⟩) s
      obtain ⟨s', hsl, -, r, hr, hth⟩ := exists_through M hβ hG' hqG hηa hηq ℓ
      exact ⟨s', hsl, hηa, r, hr, hth⟩
    · have hηθ : η ∈ θ := mem_of_not_subset (isOrdinal_of_mem_dom M hβ hqP hθ)
        (isOrdinal_of_mem_dom M hβ hqP hηq) fun h => hc ((mem_wR_iff he hηq).mpr h)
      exact hfz η hηq hηθ s
  · intro f hf hOn
    have h1 := hcor f hf hOn (zfNat j) (ZFSet.mem_insert _ _)
    constructor
    · intro hbit
      rw [hbit] at h1
      exact h1
    · intro hX
      exact hfun _ _ _ h1 hX

end E1154.CTM.Iterand
