import E1154.CTM.TailEvalW

/-!
# The canonical evaluation of ground tables: the bits (WP3b, for `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 step 4): the bits tables of a condition read
the name of the real along the generic history.

* `digit_rawW`: for a `P_β`-generic `G'` through `q` and a condition `q₀` whose bits tables are
  `BT`, the raw bits reading of `BT` gives digit `j` as `1` iff `(j, 1)` lies in the evaluation
  of the name `τ`.

The combinatorial part is `TailEvalWCore.digit_rawBits_of_table`.

Search record (26 Dec 2026): `TailValid` (`BitsTab`), WP2's `TailRound` (`ReadsBy`, `OnBranch`),
`TailCone` (`exists_through`), `TailEvalW`, `TailEvalWCore`, topology-by-example
(`apply_mem_codomain`, `mem_st`). New: everything below.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel FilterMiller

variable (M : CTM.{u}) {β : ZFSet.{u}} (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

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
