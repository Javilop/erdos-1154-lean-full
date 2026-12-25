/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license.
-/
import TopologyByExample.Forcing.Layer014
import TopologyByExample.Forcing.FilterMiller.Calculus

/-!
# The quotient by a projection is generic over the intermediate model

Let `R` be a forcing poset of a countable transitive model `M` and `P` a subposet with a
projection `f : R → P`. Examples are the stages `P_θ ⊆ P_δ` of a countable support iteration
with `f q = q ↾ θ`. Then:
* the conditions of an `M`-generic `G` on `R` that lie in `P` form an `M`-generic
  filter `G_P` on `P`;
* in `N = M[G_P]`, the set `R/G_P = {r ∈ R : f r ∈ G}`, ordered as in `R`, is a forcing poset;
* `G` is `N`-generic on it.

This gives the poset `Q` and the generic `H` of `E1154.CTM.TailForm`. It keeps the concrete
description `quotient_P` / `quotient_le_iff` of the conditions and the order.

The proof of genericity: for a name `Ḋ` of a dense set, the set of `r ∈ R` below some
`p ∈ P` and some `d` with `p ⊩ ď ∈ Ḋ` is in `M`, by the definability of `ForcesMem`.
`G` meets it or meets the conditions with no extension in it. The second case contradicts
density, by the truth lemma and the amalgamation axiom of the projection.

Search record (reuse first, 25 Dec 2026):
* topology-by-example@bc1c08a has `CompleteEmbedding.preimage_isGeneric` (Layer016, the
  first half: generic filters pull back), `twoStep_generic_split` (two-step iterations only),
  and `csIterInclEmbedding` / `csIterConcat` (countable support). It has no quotient
  `P_δ / G_θ` as a forcing poset of `M[G_θ]` and no factor lemma for embeddings or
  projections.
* Mathlib has no forcing posets of transitive models.
* `gh search code "quotient forcing generic intermediate model" --language lean` and
  `gh search code "factor lemma" --language lean` found nothing applicable.
Generic piece: it lives in the `ForcingToolkit.CTM` namespace, for the toolkit.
-/

universe u

noncomputable section

namespace ForcingToolkit.CTM

open TopologyByExample.Forcing

section Projection

variable {M : Set ZFSet.{u}} [TransitiveModel M]

/-- A projection of the poset `R` onto the subposet `P`, with its graph in the model. -/
structure Projection (P R : ForcingPoset M) where
  /-- The projection map. -/
  f : ZFSet.{u} → ZFSet.{u}
  /-- Its graph, a set of the model. -/
  graph : ZFSet.{u}
  graph_mem : graph ∈ M
  mem_graph : ∀ r ∈ R.P, ∀ x, ZFSet.pair r x ∈ graph ↔ x = f r
  sub : ∀ p ∈ P.P, p ∈ R.P
  le_of_le : ∀ ⦃p q⦄, P.Le p q → R.Le p q
  f_mem : ∀ r ∈ R.P, f r ∈ P.P
  le_f : ∀ r ∈ R.P, R.Le r (f r)
  f_mono : ∀ ⦃r r'⦄, R.Le r r' → P.Le (f r) (f r')
  f_id : ∀ p ∈ P.P, f p = p
  /-- A strengthening of the projection of `d` amalgamates with `d`. -/
  amalg : ∀ d ∈ R.P, ∀ s ∈ P.P, P.Le s (f d) → ∃ d' ∈ R.P, R.Le d' d ∧ R.Le d' s

/-- The members of `G` that are conditions of `P`. -/
def genOn (P : ForcingPoset M) (G : Set ZFSet.{u}) : Set ZFSet.{u} := {p | p ∈ P.P ∧ p ∈ G}

namespace Projection

variable {P R : ForcingPoset M} (π : Projection P R) {G : Set ZFSet.{u}}

theorem f_mem_of_mem (hG : IsGeneric R G) {r : ZFSet.{u}} (hr : r ∈ G) : π.f r ∈ G :=
  hG.upward hr (π.sub _ (π.f_mem _ (hG.subset hr))) (π.le_f _ (hG.subset hr))

include π in
/-- The conditions of `G` lying in `P` form an `M`-generic filter on `P`. -/
theorem isGeneric_genOn (hG : IsGeneric R G) : IsGeneric P (genOn P G) where
  subset := fun _ hp => hp.1
  one_mem := ⟨P.one_mem_P, hG.upward (π.f_mem_of_mem hG hG.one_mem) (π.sub _ P.one_mem_P)
    (π.le_of_le (P.le_one _ (π.f_mem _ R.one_mem_P)))⟩
  upward := fun _ q hp hq hpq => ⟨hq, hG.upward hp.2 (π.sub q hq) (π.le_of_le hpq)⟩
  directed := fun p q hp hq => by
    obtain ⟨r, hr, hrp, hrq⟩ := hG.directed hp.2 hq.2
    have hrp' := π.f_mono hrp
    have hrq' := π.f_mono hrq
    rw [π.f_id p hp.1] at hrp'
    rw [π.f_id q hq.1] at hrq'
    exact ⟨π.f r, ⟨π.f_mem r (hG.subset hr), π.f_mem_of_mem hG hr⟩, hrp', hrq'⟩
  meets_dense := fun D hDM hD => by
    have hPP := P.P_mem
    have hD'M : ZFSet.sep (fun r => ∃ d ∈ D, d ∈ P.P ∧ R.Le r d) R.P ∈ M :=
      TransitiveModel.sep_mem_of_definable (by zfdef [definable_le R]) R.P_mem
    obtain ⟨r, hrG, hrD'⟩ := hG.meets_dense _ hD'M fun r hr => by
      obtain ⟨d, hdD, hdr⟩ := hD _ (π.f_mem r hr)
      obtain ⟨d', hd', hd'r, hd'd⟩ := π.amalg r hr d hdr.mem_left hdr
      exact ⟨d', ZFSet.mem_sep.mpr ⟨hd', d, hdD, hdr.mem_left, hd'd⟩, hd'r⟩
    obtain ⟨-, d, hdD, hdP, hrd⟩ := ZFSet.mem_sep.mp hrD'
    exact ⟨d, ⟨hdP, hG.upward hrG (π.sub d hdP) hrd⟩, hdD⟩

/-- The quotient conditions: those whose projection is in `G`. -/
def quotP (G : Set ZFSet.{u}) : ZFSet.{u} := ZFSet.sep (fun r => π.f r ∈ G) R.P

theorem mem_quotP {r : ZFSet.{u}} : r ∈ π.quotP G ↔ r ∈ R.P ∧ π.f r ∈ G := ZFSet.mem_sep

theorem mem_quotP_of_mem (hG : IsGeneric R G) {r : ZFSet.{u}} (hr : r ∈ G) : r ∈ π.quotP G :=
  π.mem_quotP.mpr ⟨hG.subset hr, π.f_mem_of_mem hG hr⟩

/-- The order of the quotient: the order of `R` restricted to the quotient conditions. -/
def quotLe (G : Set ZFSet.{u}) : ZFSet.{u} := R.le ∩ ZFSet.prod (π.quotP G) (π.quotP G)

theorem mem_quotLe {a b : ZFSet.{u}} :
    ZFSet.pair a b ∈ π.quotLe G ↔ a ∈ π.quotP G ∧ b ∈ π.quotP G ∧ R.Le a b := by
  rw [quotLe, ZFSet.mem_inter, ZFSet.pair_mem_prod]
  exact ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩

/-- Sets dense in some sense for the names: below a condition of `P` forcing `ď ∈ Ḋ`
and below `d`. -/
def forcedBelow (P R : ForcingPoset M) (Dn : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun r => ∃ p ∈ P.P, ∃ d ∈ R.P, R.Le r p ∧ R.Le r d ∧
    ∃ c ∈ M, c = check P.one d ∧ ForcesMem P p c Dn) R.P

theorem forcedBelow_mem (P R : ForcingPoset M) {Dn : ZFSet.{u}} (hDn : Dn ∈ M) :
    forcedBelow P R Dn ∈ M := by
  have hPP := P.P_mem
  have hRP := R.P_mem
  exact TransitiveModel.sep_mem_of_definable
    (by zfdef [definable_le R, definable2_check P.one_mem, definable3_forcesMem P]) R.P_mem

/-- The conditions in `E` or with no extension in `E`. -/
def decided (R : ForcingPoset M) (E : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun r => r ∈ E ∨ ∀ r' ∈ R.P, R.Le r' r → r' ∉ E) R.P

theorem decided_mem (R : ForcingPoset M) {E : ZFSet.{u}} (hE : E ∈ M) : decided R E ∈ M := by
  have hRP := R.P_mem
  exact TransitiveModel.sep_mem_of_definable (by zfdef [definable_le R]) R.P_mem

theorem decided_dense (R : ForcingPoset M) (E : ZFSet.{u}) : R.IsDense (decided R E) := by
  intro r hr
  by_cases h : ∃ r' ∈ R.P, R.Le r' r ∧ r' ∈ E
  · obtain ⟨r', hr', hr'r, hr'E⟩ := h
    exact ⟨r', ZFSet.mem_sep.mpr ⟨hr', Or.inl hr'E⟩, hr'r⟩
  · push Not at h
    exact ⟨r, ZFSet.mem_sep.mpr ⟨hr, Or.inr fun r' hr' hle => h r' hr' hle⟩, R.le_refl r hr⟩

end Projection

end Projection

section Quotient

variable {M : CTM.{u}} {P R : ForcingPoset M.carrier} (π : Projection P R)
  {G : Set ZFSet.{u}} (hG : IsGeneric R G)

namespace Projection

include hG in
theorem quotP_mem : π.quotP G ∈ (M.extend P (π.isGeneric_genOn hG)).carrier := by
  have hGP := π.isGeneric_genOn hG
  have hsub := subset_genericExtension P hGP.one_mem
  have hRP : R.P ∈ (M.extend P hGP).carrier := hsub R.P_mem
  have hgr : π.graph ∈ (M.extend P hGP).carrier := hsub π.graph_mem
  have hgs : genericSet P (genOn P G) ∈ (M.extend P hGP).carrier :=
    genericSet_mem_genericExtension P hGP.toIsFilter
  have heq : π.quotP G = ZFSet.sep
      (fun r => ∃ x ∈ genericSet P (genOn P G), ZFSet.pair r x ∈ π.graph) R.P := by
    ext r
    rw [mem_quotP, ZFSet.mem_sep]
    constructor
    · rintro ⟨hr, hf⟩
      exact ⟨hr, π.f r, (mem_genericSet hGP.subset).mpr ⟨π.f_mem r hr, hf⟩,
        (π.mem_graph r hr _).mpr rfl⟩
    · rintro ⟨hr, x, hx, hrx⟩
      obtain rfl := (π.mem_graph r hr x).mp hrx
      exact ⟨hr, ((mem_genericSet hGP.subset).mp hx).2⟩
  rw [heq]
  exact TransitiveModel.sep_mem_of_definable (by zfdef) hRP

/-- The quotient `R / G_P` as a forcing poset of `M[G_P]`. -/
def quotient : ForcingPoset (M.extend P (π.isGeneric_genOn hG)).carrier where
  P := π.quotP G
  le := π.quotLe G
  one := R.one
  P_mem := π.quotP_mem hG
  le_mem := TransitiveModel.inter_mem
    (subset_genericExtension P (π.isGeneric_genOn hG).one_mem R.le_mem)
    (TransitiveModel.prod_mem (π.quotP_mem hG) (π.quotP_mem hG))
  one_mem := subset_genericExtension P (π.isGeneric_genOn hG).one_mem R.one_mem
  one_mem_P := π.mem_quotP_of_mem hG hG.one_mem
  le_subset := fun _ hz => (ZFSet.mem_inter.mp hz).2
  le_refl := fun p hp => π.mem_quotLe.mpr ⟨hp, hp, R.le_refl p (π.mem_quotP.mp hp).1⟩
  le_trans := fun _ _ _ h1 h2 => by
    obtain ⟨ha, -, h1⟩ := π.mem_quotLe.mp h1
    obtain ⟨-, hc, h2⟩ := π.mem_quotLe.mp h2
    exact π.mem_quotLe.mpr ⟨ha, hc, R.le_trans h1 h2⟩
  le_one := fun p hp => π.mem_quotLe.mpr
    ⟨hp, π.mem_quotP_of_mem hG hG.one_mem, R.le_one p (π.mem_quotP.mp hp).1⟩

theorem quotient_P : (π.quotient hG).P = π.quotP G := rfl

theorem quotient_one : (π.quotient hG).one = R.one := rfl

theorem quotient_le_iff {a b : ZFSet.{u}} :
    (π.quotient hG).Le a b ↔ a ∈ π.quotP G ∧ b ∈ π.quotP G ∧ R.Le a b :=
  π.mem_quotLe

/-- **Factor lemma.** `G` is generic over `M[G_P]` on the quotient `R / G_P`. -/
theorem quotient_isGeneric : IsGeneric (π.quotient hG) G := by
  have hGP := π.isGeneric_genOn hG
  refine ⟨⟨fun r hr => π.mem_quotP_of_mem hG hr, hG.one_mem, ?_, ?_⟩, ?_⟩
  · intro x y hx hy hxy
    exact hG.upward hx (π.mem_quotP.mp hy).1 ((π.quotient_le_iff hG).mp hxy).2.2
  · intro x y hx hy
    obtain ⟨z, hz, hzx, hzy⟩ := hG.directed hx hy
    have hzQ := π.mem_quotP_of_mem hG hz
    exact ⟨z, hz, (π.quotient_le_iff hG).mpr ⟨hzQ, π.mem_quotP_of_mem hG hx, hzx⟩,
      (π.quotient_le_iff hG).mpr ⟨hzQ, π.mem_quotP_of_mem hG hy, hzy⟩⟩
  · intro D hDN hD
    obtain ⟨Dn, hDnM, hDnName, rfl⟩ := hDN
    have hRP := R.P_mem
    have hEM := forcedBelow_mem P R hDnM
    obtain ⟨r, hrG, hrF⟩ := hG.meets_dense _ (decided_mem R hEM) (decided_dense R _)
    obtain ⟨-, hrF⟩ := ZFSet.mem_sep.mp hrF
    rcases hrF with hrE | hno
    · obtain ⟨-, p, hp, d, hd, hrp, hrd, c, hcM, rfl, hF⟩ := ZFSet.mem_sep.mp hrE
      have hpG : p ∈ genOn P G := ⟨hp, hG.upward hrG (π.sub p hp) hrp⟩
      refine ⟨d, hG.upward hrG hd hrd, ?_⟩
      have := (truth_mem hGP hcM hDnM (isName_check P.one_mem_P d) hDnName).mpr ⟨p, hpG, hF⟩
      rwa [val_check hGP.one_mem] at this
    · exfalso
      obtain ⟨d, hdD, hdr⟩ := hD r (π.mem_quotP_of_mem hG hrG)
      obtain ⟨hdQ, -, hdr⟩ := (π.quotient_le_iff hG).mp hdr
      obtain ⟨hdR, hfdG⟩ := π.mem_quotP.mp hdQ
      have hckM := check_mem P.one_mem (TransitiveModel.trans hRP hdR)
      have hdval : val (genOn P G) (check P.one d) ∈ val (genOn P G) Dn := by
        rwa [val_check hGP.one_mem]
      obtain ⟨p, hpG, hF⟩ :=
        (truth_mem hGP hckM hDnM (isName_check P.one_mem_P d) hDnName).mp hdval
      obtain ⟨s, hsG, hsp, hsf⟩ := hGP.directed hpG ⟨π.f_mem d hdR, hfdG⟩
      obtain ⟨d', hd'R, hd'd, hd's⟩ := π.amalg d hdR s hsG.1 hsf
      exact hno d' hd'R (R.le_trans hd'd hdr) (ZFSet.mem_sep.mpr
        ⟨hd'R, p, hpG.1, d, hdR, R.le_trans hd's (π.le_of_le hsp), hd'd, _, hckM, rfl, hF⟩)

/-- Density transfers to the quotient: a ground-model definable property dense in `R`
is dense in `R / G_P`. This is the shape of `TailForm.tf_dense`. -/
theorem quotient_dense_of_dense {TF : ZFSet.{u} → Prop} (hTF : Definable1 M.carrier TF)
    (hd : ∀ p ∈ R.P, ∃ q ∈ R.P, R.Le q p ∧ TF q) :
    ∀ q ∈ (π.quotient hG).P, ∃ q' ∈ (π.quotient hG).P, (π.quotient hG).Le q' q ∧ TF q' := by
  intro q hq
  have hGP := π.isGeneric_genOn hG
  obtain ⟨hqR, hfqG⟩ := π.mem_quotP.mp hq
  have hPP := P.P_mem
  have hRP := R.P_mem
  have hgr := π.graph_mem
  have hqM : q ∈ M.carrier := TransitiveModel.trans hRP hqR
  have hfqM : π.f q ∈ M.carrier := TransitiveModel.trans hPP (π.f_mem q hqR)
  have hDM : ZFSet.sep (fun s => (∃ q' ∈ R.P, TF q' ∧ R.Le q' q ∧ ZFSet.pair q' s ∈ π.graph) ∨
      ¬ ∃ t ∈ P.P, P.Le t s ∧ P.Le t (π.f q)) P.P ∈ M.carrier :=
    TransitiveModel.sep_mem_of_definable
      (by zfdef [hTF, definable_le R, definable_le P]) hPP
  obtain ⟨s, hsG, hsD⟩ := hGP.meets_dense _ hDM fun s0 hs0 => by
    by_cases hc : ∃ t ∈ P.P, P.Le t s0 ∧ P.Le t (π.f q)
    · obtain ⟨s1, hs1, hs10, hs1q⟩ := hc
      obtain ⟨q1, hq1, hq1q, hq1s⟩ := π.amalg q hqR s1 hs1 hs1q
      obtain ⟨q', hq', hq'1, hTFq'⟩ := hd q1 hq1
      have h1 : P.Le (π.f q') s1 := by
        have := π.f_mono (R.le_trans hq'1 hq1s)
        rwa [π.f_id s1 hs1] at this
      exact ⟨π.f q', ZFSet.mem_sep.mpr ⟨π.f_mem q' hq', Or.inl ⟨q', hq', hTFq',
        R.le_trans hq'1 hq1q, (π.mem_graph q' hq' _).mpr rfl⟩⟩, P.le_trans h1 hs10⟩
    · exact ⟨s0, ZFSet.mem_sep.mpr ⟨hs0, Or.inr hc⟩, P.le_refl s0 hs0⟩
  obtain ⟨-, hs⟩ := ZFSet.mem_sep.mp hsD
  rcases hs with ⟨q', hq', hTFq', hq'q, hgr'⟩ | hinc
  · have hfs := (π.mem_graph q' hq' s).mp hgr'
    have hq'Q : q' ∈ π.quotP G := π.mem_quotP.mpr ⟨hq', by rw [← hfs]; exact hsG.2⟩
    exact ⟨q', hq'Q, (π.quotient_le_iff hG).mpr ⟨hq'Q, hq, hq'q⟩, hTFq'⟩
  · obtain ⟨t, htG, hts, htq⟩ := hGP.directed hsG ⟨π.f_mem q hqR, hfqG⟩
    exact (hinc ⟨t, htG.1, hts, htq⟩).elim

end Projection

end Quotient

end ForcingToolkit.CTM

end
