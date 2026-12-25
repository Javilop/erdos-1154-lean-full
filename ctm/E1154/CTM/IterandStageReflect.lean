import TopologyByExample.Forcing.Miller.ReflectGround
import TopologyByExample.Forcing.Miller.ReflectClosure
import TopologyByExample.Forcing.ProperIteration.CH
import TopologyByExample.Forcing.ProperIteration.Stages
import TopologyByExample.Forcing.Examples.CardinalInjectionHelpers

/-!
# Reflection to initial stages of a countable support iteration of length `ω₂`

Let `spec` be a countable support iteration of length `ω₂` over a countable transitive model
`M` of `CH` whose iterands satisfy the isomorphism condition (`AllPic spec`). This file
reflects definable increasing tests on subsets of a countable ground set to a single stage
`α < ω₂` of uncountable cofinality, and traces membership in a set of reals of the final model
named by a ground name back to the generic filter below `α`.

The statements and proofs are those of topology-by-example's `Miller/ReflectStage.lean`,
`ReflectEarly.lean`, `ReflectContinuity.lean`, `ReflectTests.lean` and `ReflectTrace.lean`
(Apache-2.0, © David R. MacIver; written by Codex under his direction). Those files are stated
for the Miller iteration `millerIterSpec` only, so they cannot be imported for another
iteration. Here they are parametrised by `spec`. The only facts about the Miller iteration that
they used are replaced by the general ones of `ProperIteration`: properness of every stage
(`AllPic.isProper_stage`), `CH` at every stage below `ω₂` (`ProperIteration.csIter_ch`) and the
preservation of `ω₂` (`AllPic.alephNatIn_eq`). `Trace` and its lemmas are stated for subsets of
any countable ground set `Z`, not only `ω`. The stage models are those of `generic_upTo`.

The parts of topology-by-example's development that are already general are imported:
`codes`, `bit`, `exists_code`, `code_eval_def`, `code_name` (`ReflectCodes`), `lift_def`
(`ReflectGround`), `CountablyBounded`, `regular_bound`, `exists_closure`,
`countablyBounded_of_regular` (`ReflectBound`, `ReflectClosure`).

## Search record (25 Dec 2026)

topology-by-example@bc1c08a: `Miller/Reflect*.lean` (above), `ProperIteration/Stages.lean`
(`generic_upTo`, `upTo_subset`, `exists_stage_of_subset`), `ProperIteration/CH.lean`. No
reflection lemma for a general iteration exists there. Mathlib has no forcing. `gh search code`
for `CountablyBounded`, `reflect` with `csIterPoset`: only topology-by-example.
-/

universe u

namespace ForcingToolkit.CTM.StageReflect

open TopologyByExample.Forcing TransitiveModel ProperIteration
open MillerReflect (codes codes_mem mem_codes bit exists_code code_eval_def code_name lift_def
  CountablyBounded regular_bound exists_closure countablyBounded_of_regular)

/-- The whole iteration of length `ω₂`. -/
noncomputable abbrev fullPoset (M : CTM.{u}) (spec : CSIterSpec M (aleph2In M.carrier)) :
    ForcingPoset M.carrier :=
  csIterPoset M spec (ZFSet.mem_insert _ _)

variable (M : CTM.{u}) (spec : CSIterSpec M (aleph2In M.carrier)) {G : Set ZFSet.{u}}
  (hG : IsGeneric (fullPoset M spec) G)

/-- The final model. -/
noncomputable abbrev finalModel : CTM.{u} := M.extend (fullPoset M spec) hG

/-- The model of the stage `α < ω₂`. -/
noncomputable abbrev stage {α : ZFSet.{u}} (hα : α ∈ aleph2In M.carrier) : CTM.{u} :=
  M.extend _ (generic_upTo hG hα)

/-! ### Stages -/

theorem ground_subset : M.carrier ⊆ (finalModel M spec hG).carrier :=
  subset_genericExtension _ hG.one_mem

theorem stage_subset {α : ZFSet.{u}} (hα : α ∈ aleph2In M.carrier) :
    (stage M spec hG hα).carrier ⊆ (finalModel M spec hG).carrier :=
  upTo_subset hG hα

theorem length_eq (hAll : AllPic spec) (hCH : CHIn M.carrier) :
    aleph2In (finalModel M spec hG).carrier = aleph2In M.carrier :=
  hAll.alephNatIn_eq hCH hG 2

/-- A power set of a countable ground set computed at a stage has size at most `ℵ₁` in the
final model. -/
theorem small (hAll : AllPic spec) (hCH : CHIn M.carrier) {α Z : ZFSet.{u}}
    (hα : α ∈ aleph2In M.carrier) (hz : Z ∈ M.carrier) (hc : IsCountableIn M.carrier Z) :
    HasInjectionIn (finalModel M spec hG).carrier
      (powersetIn (stage M spec hG hα).carrier Z) (aleph1In (finalModel M spec hG).carrier) := by
  let P := csIterPoset M spec (ZFSet.mem_insert_of_mem _ hα)
  have hk := generic_upTo hG hα
  let A := (stage M spec hG hα).carrier
  have : TransitiveModel A := (stage M spec hG hα).model
  have hg : M.carrier ⊆ A := subset_genericExtension P hk.one_mem
  have he : aleph1In (finalModel M spec hG).carrier = aleph1In A :=
    (proper_preserves_aleph1 M _ (hAll.isProper_stage (ZFSet.mem_insert _ _)) hG).trans
      (proper_preserves_aleph1 M P (hAll.isProper_stage (ZFSet.mem_insert_of_mem _ hα)) hk).symm
  obtain ⟨f, hf, hfi⟩ := hc
  have hu : HasInjectionIn A Z ZFSet.omega := ⟨f, hg hf, hfi⟩
  obtain ⟨e, hem, hei⟩ := hasInjectionIn_trans (powersetIn_mem (hg hz))
    (powersetIn_mem omega_mem) aleph1In_mem
    (hasInjectionIn_powersetIn_of_hasInjectionIn (hg hz) omega_mem hu)
    (ProperIteration.csIter_ch spec hCH hAll hα hk)
  rw [he]
  exact ⟨e, stage_subset M spec hG hα hem, hei⟩

/-! ### Early codes -/

variable {Z x σ α β p : ZFSet.{u}}

/-- All the conditions in a code have support contained in `β`. -/
def Early (Z σ β : ZFSet.{u}) : Prop :=
  ∀ t ∈ dom (check (fullPoset M spec).one Z), ∀ p ∈ (fullPoset M spec).P,
    ZFSet.pair t p ∈ σ → ∀ i ∈ dom p, i ∈ β

theorem early_def (hz : Z ∈ M.carrier) :
    Definable2 (finalModel M spec hG).carrier (Early M spec Z) :=
  DefinablePred.ball_const trans (ground_subset M spec hG
    (dom_mem (check_mem (fullPoset M spec).one_mem hz)))
    (DefinablePred.ball_const trans (ground_subset M spec hG (fullPoset M spec).P_mem)
      ((PureDelta0.pair_mem 1 0 2).toDefinablePred.imp
        (PureDelta0.ball_dom 0 (PureDelta0.mem 0 4)).toDefinablePred))

theorem Early.mono (he : Early M spec Z σ β) (h : β ⊆ α) : Early M spec Z σ α :=
  fun t ht p hp hy _ hi ↦ h (he t ht p hp hy _ hi)

/-- A set is read by an early code. -/
def Appears (G : Set ZFSet.{u}) (Z x β : ZFSet.{u}) : Prop :=
  ∃ σ ∈ codes (fullPoset M spec) Z, val G σ = x ∧ Early M spec Z σ β

theorem appears_def (hz : Z ∈ M.carrier) :
    Definable2 (finalModel M spec hG).carrier (Appears M spec G Z) := by
  have he := code_eval_def (fullPoset M spec) hG
    (N := (finalModel M spec hG).carrier) (fun _ h ↦ h) hz
  refine (DefinablePred.bex_const trans
    (ground_subset M spec hG (codes_mem (fullPoset M spec) hz))
    ((he.reindex (fun | 0 => 0 | _ => 1)).and
      ((early_def M spec hG hz).reindex (fun | 0 => 0 | _ => 2)))).of_iff fun ρ _ ↦ ?_
  exact ⟨fun ⟨σ, hs, ⟨_, he⟩, hn⟩ ↦ ⟨σ, hs, he, hn⟩,
    fun ⟨σ, hs, he, hn⟩ ↦ ⟨σ, hs, ⟨hs, he⟩, hn⟩⟩

theorem Appears.mono (ha : Appears M spec G Z x β) (h : β ⊆ α) : Appears M spec G Z x α := by
  obtain ⟨σ, hs, he, hn⟩ := ha
  exact ⟨σ, hs, he, Early.mono M spec hn h⟩

/-- The poset of the stage `β`. -/
noncomputable abbrev poset (hβ : β ∈ aleph2In M.carrier) :=
  csIterPoset M spec (ZFSet.mem_insert_of_mem _ hβ)

theorem ground_stage (hβ : β ∈ aleph2In M.carrier) :
    M.carrier ⊆ (stage M spec hG hβ).carrier :=
  subset_genericExtension (poset M spec hβ) (generic_upTo hG hβ).one_mem

theorem poset_iff (hβ : β ∈ aleph2In M.carrier) :
    p ∈ (poset M spec hβ).P ↔ p ∈ (fullPoset M spec).P ∧ dom p ⊆ β := by
  constructor
  · intro hp
    exact ⟨csIterP_mono spec (trans aleph2In_mem hβ) aleph2In_mem
      (isOrdinal_aleph2In.isTransitive _ hβ) hp,
      ((mem_csIterP spec (ZFSet.mem_insert_of_mem _ hβ)).mp hp).2.2.1⟩
  · rintro ⟨hp, hsub⟩
    have hh := (mem_csIterP spec (ZFSet.mem_insert _ _)).mp hp
    have hr : restrict p β = p := by
      ext z
      rw [mem_restrict]
      refine ⟨fun h ↦ h.1, fun hz ↦ ?_⟩
      obtain ⟨γ, v, he⟩ := hh.2.1.1 z hz
      exact ⟨hz, γ, hsub (mem_dom.mpr ⟨v, he ▸ hz⟩), v, he⟩
    exact hr ▸ csIterP_restrict_mem spec (isOrdinal_aleph2In.mem hβ)
      (trans aleph2In_mem hβ) aleph2In_mem hp

theorem code_iff (hβ : β ∈ aleph2In M.carrier) (hz : Z ∈ M.carrier) :
    σ ∈ codes (poset M spec hβ) Z ↔ σ ∈ codes (fullPoset M spec) Z ∧ Early M spec Z σ β := by
  rw [mem_codes _ hz, mem_codes _ hz]
  constructor
  · rintro ⟨hs, hsub⟩
    refine ⟨⟨hs, fun y hy ↦ ?_⟩, fun t _ p _ he _ hi ↦
      ((poset_iff M spec hβ).mp (ZFSet.pair_mem_prod.mp (hsub he)).2).2 hi⟩
    obtain ⟨t, ht, p, hp, rfl⟩ := ZFSet.mem_prod.mp (hsub hy)
    exact ZFSet.pair_mem_prod.mpr ⟨ht, ((poset_iff M spec hβ).mp hp).1⟩
  · rintro ⟨⟨hs, hsub⟩, he⟩
    refine ⟨hs, fun y hy ↦ ?_⟩
    obtain ⟨t, ht, p, hp, rfl⟩ := ZFSet.mem_prod.mp (hsub hy)
    exact ZFSet.pair_mem_prod.mpr
      ⟨ht, (poset_iff M spec hβ).mpr ⟨hp, fun _ hi ↦ he t ht p hp hy _ hi⟩⟩

include hG in
/-- Early codes have the same value under the generic filter of the stage. -/
theorem early_val (hβ : β ∈ aleph2In M.carrier) (hz : Z ∈ M.carrier)
    (hs : σ ∈ codes (poset M spec hβ) Z) :
    val (upTo (S := spec) β G) σ = val G σ := by
  ext z
  rw [bit _ (generic_upTo hG hβ).one_mem hz hs,
    bit _ hG.one_mem hz ((code_iff M spec hβ hz).mp hs).1]
  exact ⟨fun ⟨p, hp, he⟩ ↦ ⟨p, hp.2, he⟩, fun ⟨p, hp, he⟩ ↦ ⟨p,
    ⟨(ZFSet.pair_mem_prod.mp (((mem_codes _ hz).mp hs).2 he)).2, hp⟩, he⟩⟩

/-- For subsets of a ground set, appearing by `β` is membership in the model of the stage. -/
theorem appears_iff (hβ : β ∈ aleph2In M.carrier) (hz : Z ∈ M.carrier)
    (hsub : x ⊆ Z) : Appears M spec G Z x β ↔ x ∈ (stage M spec hG hβ).carrier := by
  constructor
  · rintro ⟨σ, hs, he, hn⟩
    have hσ := (code_iff M spec hβ hz).mpr ⟨hs, hn⟩
    exact ⟨_, trans (codes_mem _ hz) hσ, code_name _ hz hσ,
      (early_val M spec hG hβ hz hσ).trans he⟩
  · intro hx
    obtain ⟨σ, hs, he⟩ := exists_code _ (generic_upTo hG hβ) hz hx hsub
    exact ⟨_, ((code_iff M spec hβ hz).mp hs).1, (early_val M spec hG hβ hz hs).symm.trans he,
      ((code_iff M spec hβ hz).mp hs).2⟩

/-! ### Continuity at stages of uncountable cofinality -/

theorem bounded_support (hc : CountablyBounded (finalModel M spec hG).carrier α)
    (hp : p ∈ (fullPoset M spec).P) (hs : dom p ⊆ α) :
    ∃ β ∈ α, dom p ⊆ β := by
  have hh := (mem_csIterP spec (ZFSet.mem_insert _ _)).mp hp
  obtain ⟨e, he, hei⟩ := hh.2.2.2.1
  exact hc _ (ground_subset M spec hG (dom_mem hh.1)) hs
    ⟨e, ground_subset M spec hG he, hei⟩

private def BitBy (G : Set ZFSet.{u}) (σ z β : ZFSet.{u}) :=
  ∃ p ∈ G, ZFSet.pair (check (fullPoset M spec).one z) p ∈ σ ∧ dom p ⊆ β

private theorem bitBy_def (hs : σ ∈ M.carrier) :
    Definable2 (finalModel M spec hG).carrier (BitBy M spec G σ) := by
  have hK : genericSet (fullPoset M spec) G ∈ (finalModel M spec hG).carrier :=
    genericSet_mem_genericExtension _ hG.toIsFilter
  have ho := ground_subset M spec hG (fullPoset M spec).one_mem
  have hd := definable2_check ho
  have hmem :=
    (Delta0Pred.pair_mem_const trans nonempty (ground_subset M spec hG hs) 1 0).toDefinable
  refine (DefinablePred.ex ((hd.reindex (fun | 0 => 1 | _ => 0)).and
    (DefinablePred.bex_const trans hK (hmem.and
      (PureDelta0.ball_dom 0 (PureDelta0.mem 0 4)).toDefinablePred)))).of_iff fun ρ hρ ↦ ?_
  simp only [Function.comp_apply, envCons_zero, envCons_succ]
  constructor
  · rintro ⟨t, _, rfl, p, hp, he, hi⟩
    exact ⟨p, (mem_genericSet hG.subset).mp hp, he, fun _ h ↦ hi _ h⟩
  · rintro ⟨p, hp, he, hi⟩
    exact ⟨_, check_mem ho (hρ 0), rfl, p, (mem_genericSet hG.subset).mpr hp, he,
      fun _ h ↦ hi h⟩

include hG in
private theorem cut_down (hβ : β ∈ aleph2In M.carrier) (hz : Z ∈ M.carrier)
    (hs : σ ∈ codes (fullPoset M spec) Z)
    (hh : ∀ z ∈ val G σ, BitBy M spec G σ z β) : Appears M spec G Z (val G σ) β := by
  let T := dom (check (fullPoset M spec).one Z)
  let τ := ZFSet.pairSep (fun t p ↦ ZFSet.pair t p ∈ σ) T (poset M spec hβ).P
  have ht : τ ∈ codes (poset M spec hβ) Z := by
    have hd : Definable2 M.carrier (fun t p ↦ ZFSet.pair t p ∈ σ) :=
      (Delta0Pred.pair_mem_const trans nonempty
      (trans (codes_mem _ hz) hs) 0 1).toDefinable
    refine (mem_codes _ hz).mpr ⟨pairSep_mem hd
      (dom_mem (check_mem (fullPoset M spec).one_mem hz))
      (poset M spec hβ).P_mem, fun y hy ↦ ?_⟩
    obtain ⟨t, ht, p, hp, rfl, -⟩ := ZFSet.mem_pairSep.mp hy
    exact ZFSet.pair_mem_prod.mpr ⟨ht, hp⟩
  obtain ⟨ht', he⟩ := (code_iff M spec hβ hz).mp ht
  refine ⟨τ, ht', ZFSet.ext fun z ↦ ?_, he⟩
  rw [bit _ hG.one_mem hz ht']
  constructor
  · rintro ⟨p, hp, hm⟩
    obtain ⟨t, -, q, -, hq, hy⟩ := ZFSet.mem_pairSep.mp hm
    exact (bit _ hG.one_mem hz hs).mpr ⟨p, hp, hq.symm ▸ hy⟩
  · intro h
    obtain ⟨p, hp, hy, hdom⟩ := hh z h
    have ht := (ZFSet.pair_mem_prod.mp (((mem_codes _ hz).mp hs).2 hy)).1
    exact ⟨p, hp, ZFSet.mem_pairSep.mpr ⟨_, ht, _,
      (poset_iff M spec hβ).mpr ⟨hG.subset hp, hdom⟩, rfl, hy⟩⟩

/-- At a stage of uncountable cofinality all subsets of a countable ground set have already
appeared strictly earlier. -/
theorem earlier (ha : α ⊆ aleph2In M.carrier) (ho : α.IsOrdinal)
    (hm : α ∈ M.carrier) (hc : CountablyBounded (finalModel M spec hG).carrier α)
    (hz : Z ∈ M.carrier) (hzc : IsCountableIn M.carrier Z)
    (hx : x ∈ (finalModel M spec hG).carrier) (hsub : x ⊆ Z)
    (he : Appears M spec G Z x α) :
    ∃ β ∈ α, Appears M spec G Z x β := by
  obtain ⟨σ, hs, rfl, hn⟩ := he
  have hh (z) (hy : z ∈ val G σ) : ∃ β ∈ α, BitBy M spec G σ z β := by
    obtain ⟨p, hp, hj⟩ := (bit _ hG.one_mem hz hs).mp hy
    have ht := (ZFSet.pair_mem_prod.mp (((mem_codes _ hz).mp hs).2 hj)).1
    have hdom : dom p ⊆ α := fun _ hi ↦ hn _ ht p (hG.subset hp) hj _ hi
    obtain ⟨β, hb, hi⟩ := bounded_support M spec hG hc (hG.subset hp) hdom
    exact ⟨β, hb, p, hp, hj, hi⟩
  obtain ⟨e, hem, hei⟩ := hzc
  have hx' := isCountableIn_of_subset hx (ground_subset M spec hG hz) hsub
    ⟨e, ground_subset M spec hG hem, hei⟩
  obtain ⟨β, hb, hh'⟩ := hc.bound (ground_subset M spec hG hm) hx hx'
    (bitBy_def M spec hG (trans (codes_mem _ hz) hs)) hh
  refine ⟨β, hb, cut_down M spec hG (ha hb) hz hs fun z hy ↦ ?_⟩
  obtain ⟨γ, hg, p, hp, hj, hd⟩ := hh' z hy
  exact ⟨p, hp, hj, fun _ hi ↦ (ho.mem hb).isTransitive _ hg (hd hi)⟩

variable (hAll : AllPic spec) (hCH : CHIn M.carrier)

include hAll hCH

/-- The length of the iteration is regular in the final model. -/
theorem regular : IsRegularCardinalIn (finalModel M spec hG).carrier (aleph2In M.carrier) := by
  rw [← length_eq M spec hG hAll hCH]
  exact (isRegularCardinalIn_cardSuccIn aleph1In_mem isCardinalIn_aleph1In
    (omega_subset_alephNatIn 1)).1

/-- The first uncountable cardinal of the final model is below the length. -/
theorem first_lt : aleph1In (finalModel M spec hG).carrier ∈ aleph2In M.carrier := by
  rw [← length_eq M spec hG hAll hCH]
  exact aleph1In_mem_aleph2In

/-- Every subset of a countable ground set appears at some stage below `ω₂`. -/
theorem appears (hz : Z ∈ M.carrier) (hzc : IsCountableIn M.carrier Z)
    (hx : x ∈ (finalModel M spec hG).carrier) (hsub : x ⊆ Z) :
    ∃ β ∈ aleph2In M.carrier, Appears M spec G Z x β := by
  obtain ⟨σ, hs, he⟩ := exists_code _ hG hz hx hsub
  have hc := countablyBounded_of_regular (ground_subset M spec hG aleph2In_mem)
    (regular M spec hG hAll hCH)
    (isOrdinal_aleph2In.isTransitive _ aleph1In_mem_aleph2In omega_mem_aleph1In)
  refine earlier M spec hG (fun _ h ↦ h) isOrdinal_aleph2In aleph2In_mem hc hz hzc hx hsub
    ⟨σ, hs, he, fun _ _ p hp _ _ hi ↦ ?_⟩
  exact ((mem_csIterP spec (ZFSet.mem_insert _ _)).mp hp).2.2.1 hi

/-! ### Reflecting tests -/

/-- Bound the stages needed by a definable increasing test on a family of size at most
`ℵ₁`. -/
theorem uniform {A : ZFSet.{u}} {T : ZFSet.{u} → ZFSet.{u} → Prop}
    (ha : A ∈ (finalModel M spec hG).carrier)
    (hs : HasInjectionIn (finalModel M spec hG).carrier A
      (aleph1In (finalModel M spec hG).carrier))
    (hd : Definable2 (finalModel M spec hG).carrier T)
    (h : ∀ x ∈ A, ∃ β ∈ aleph2In M.carrier, T x β)
    (hm : ∀ x ∈ A, ∀ β γ : ZFSet.{u}, β ⊆ γ → T x β → T x γ) :
    ∃ β ∈ aleph2In M.carrier, ∀ x ∈ A, T x β := by
  obtain ⟨β, hb, hh⟩ := regular_bound (ground_subset M spec hG aleph2In_mem)
    (regular M spec hG hAll hCH) (first_lt M spec hG hAll hCH) ha hs hd h
  refine ⟨β, hb, fun x hx ↦ ?_⟩
  obtain ⟨γ, hg, ht⟩ := hh x hx
  exact hm x hx γ β ((isOrdinal_aleph2In.mem hb).isTransitive _ hg) ht

/-- Reflect a definable increasing test on subsets of a countable ground set to a single
stage of uncountable cofinality. -/
theorem reflect {T : ZFSet.{u} → ZFSet.{u} → Prop} (hz : Z ∈ M.carrier)
    (hc : IsCountableIn M.carrier Z) (hd : Definable2 (finalModel M spec hG).carrier T)
    (h : ∀ x ∈ powersetIn (finalModel M spec hG).carrier Z, ∃ β ∈ aleph2In M.carrier, T x β)
    (hm : ∀ x ∈ powersetIn (finalModel M spec hG).carrier Z,
      ∀ β γ : ZFSet.{u}, β ⊆ γ → T x β → T x γ) :
    ∃ α, ∃ hα : α ∈ aleph2In M.carrier, CountablyBounded (finalModel M spec hG).carrier α ∧
      ∀ x ∈ powersetIn (stage M spec hG hα).carrier Z, T x α := by
  let U := powersetIn (finalModel M spec hG).carrier Z
  let P (β γ : ZFSet.{u}) := ∀ x ∈ U, Appears M spec G Z x β → T x γ
  have hz' := ground_subset M spec hG hz
  have hP : Definable2 (finalModel M spec hG).carrier P :=
    DefinablePred.ball_const trans (powersetIn_mem hz')
      (((appears_def M spec hG hz).reindex (fun | 0 => 0 | _ => 1)).imp
        (hd.reindex (fun | 0 => 0 | _ => 2)))
  have hmono (β γ δ) (hsub : γ ⊆ δ) (hp : P β γ) : P β δ :=
    fun x hx he ↦ hm x hx γ δ hsub (hp x hx he)
  have hh (β) (hb : β ∈ aleph2In M.carrier) : ∃ γ ∈ aleph2In M.carrier, β ∈ γ ∧ P β γ := by
    let A := powersetIn (stage M spec hG hb).carrier Z
    have ha : A ∈ (finalModel M spec hG).carrier :=
      stage_subset M spec hG hb (powersetIn_mem (ground_stage M spec hG hb hz))
    have hsub : A ⊆ U := fun x hx ↦ by
      obtain ⟨hx', hs⟩ := (mem_powersetIn (ground_stage M spec hG hb hz)).mp hx
      exact (mem_powersetIn hz').mpr ⟨stage_subset M spec hG hb hx', hs⟩
    obtain ⟨γ, hg, hγ⟩ := uniform M spec hG hAll hCH ha (small M spec hG hAll hCH hb hz hc) hd
      (fun x hx ↦ h x (hsub hx)) (fun x hx ↦ hm x (hsub hx))
    have hpg : P β γ := fun x hx he ↦ by
      have hs := ((mem_powersetIn hz').mp hx).2
      exact hγ x ((mem_powersetIn (ground_stage M spec hG hb hz)).mpr
        ⟨(appears_iff M spec hG hb hz hs).mp he, hs⟩)
    rcases (isOrdinal_aleph2In.mem hb).mem_trichotomous (isOrdinal_aleph2In.mem hg) with
      hl | rfl | hl
    · exact ⟨γ, hg, hl, hpg⟩
    · exact ⟨_, isLimitOrdinal_aleph2In.2.2 β hb, ZFSet.mem_insert _ _,
        hmono _ _ _ (fun _ hh ↦ ZFSet.mem_insert_of_mem _ hh) hpg⟩
    · exact ⟨_, isLimitOrdinal_aleph2In.2.2 β hb, ZFSet.mem_insert _ _,
        hmono _ _ _ (fun _ hh ↦ ZFSet.mem_insert_of_mem _
          ((isOrdinal_aleph2In.mem hb).isTransitive _ hl hh)) hpg⟩
  obtain ⟨α, ha, hca, hhα⟩ := exists_closure (ground_subset M spec hG aleph2In_mem)
    (regular M spec hG hAll hCH) (first_lt M spec hG hAll hCH) hP hh
    (fun β _ γ _ δ hd hg ↦ hmono β γ δ ((isOrdinal_aleph2In.mem hd).isTransitive _ hg))
  refine ⟨α, ha, hca, fun x hx ↦ ?_⟩
  obtain ⟨hxa, hs⟩ := (mem_powersetIn (ground_stage M spec hG ha hz)).mp hx
  have hxf := stage_subset M spec hG ha hxa
  obtain ⟨β, hb, he⟩ := earlier M spec hG (isOrdinal_aleph2In.isTransitive _ ha)
    (isOrdinal_aleph2In.mem ha) (trans aleph2In_mem ha) hca hz hc hxf hs
    ((appears_iff M spec hG ha hz hs).mpr hxa)
  obtain ⟨γ, hg, hbg, hp⟩ := hhα β hb
  exact hp x ((mem_powersetIn hz').mpr ⟨hxf, hs⟩)
    (Appears.mono M spec he (((isOrdinal_aleph2In.mem ha).mem hg).isTransitive _ hbg))

omit hAll hCH

/-! ### Traces of membership in a named set -/

variable {C a : ZFSet.{u}}

/-- A code of a subset of `Z` forced by `p` to belong to a member of a fixed ground set of
names. -/
def Witness (Z C p τ σ : ZFSet.{u}) : Prop :=
  p ∈ (fullPoset M spec).P ∧ τ ∈ codes (fullPoset M spec) Z ∧
    σ ∈ C ∧ ForcesMem (fullPoset M spec) p τ σ

theorem witness_def {N : Set ZFSet.{u}} [TransitiveModel N] (h : M.carrier ⊆ N)
    (hz : Z ∈ M.carrier) (hc : C ∈ M.carrier) : Definable3 N (Witness M spec Z C) :=
  lift_def h (fullPoset M spec).P_mem (codes_mem _ hz) hc
    (definable3_forcesMem (fullPoset M spec))

/-- In the final model, `τ` reads `a`, and the generic filter below `β` has already forced
the membership of `τ` in `σ`. -/
def Trace (G : Set ZFSet.{u}) (Z C σ a β : ZFSet.{u}) : Prop :=
  ∃ τ ∈ codes (fullPoset M spec) Z, val G τ = a ∧ Early M spec Z τ β ∧
    ∃ p ∈ G, dom p ⊆ β ∧ Witness M spec Z C p τ σ

theorem Trace.mono (ht : Trace M spec G Z C σ a β) (hs : β ⊆ α) :
    Trace M spec G Z C σ a α := by
  obtain ⟨τ, hτ, he, hn, p, hp, hd, hw⟩ := ht
  exact ⟨τ, hτ, he, Early.mono M spec hn hs, p, hp, fun _ h ↦ hs (hd h), hw⟩

theorem trace_def (hz : Z ∈ M.carrier) (hc : C ∈ M.carrier) :
    Definable3 (finalModel M spec hG).carrier (Trace M spec G Z C) := by
  have he := code_eval_def (fullPoset M spec) hG
    (N := (finalModel M spec hG).carrier) (fun _ h ↦ h) hz
  have hm := witness_def M spec (ground_subset M spec hG) hz hc
  have hK : genericSet (fullPoset M spec) G ∈ (finalModel M spec hG).carrier :=
    genericSet_mem_genericExtension _ hG.toIsFilter
  refine (DefinablePred.bex_const trans
    (ground_subset M spec hG (codes_mem (fullPoset M spec) hz))
    ((he.reindex (fun | 0 => 0 | _ => 2)).and
      (((early_def M spec hG hz).reindex (fun | 0 => 0 | _ => 3)).and
        (DefinablePred.bex_const trans hK
          ((PureDelta0.ball_dom 0 (PureDelta0.mem 0 5)).toDefinablePred.and
            (hm.reindex (fun | 0 => 0 | 1 => 1 | _ => 2))))))).of_iff fun _ _ ↦ ?_
  exact ⟨fun ⟨τ, hτ, ⟨_, he⟩, hn, p, hp, hd, hw⟩ ↦
    ⟨τ, hτ, he, hn, p, (mem_genericSet hG.subset).mp hp, fun _ h ↦ hd _ h, hw⟩,
    fun ⟨τ, hτ, he, hn, p, hp, hd, hw⟩ ↦
      ⟨τ, hτ, ⟨hτ, he⟩, hn, p, (mem_genericSet hG.subset).mpr hp, fun _ h ↦ hd h, hw⟩⟩

include hAll hCH in
/-- Every actual membership has a trace by some stage. -/
theorem trace_eventually (hz : Z ∈ M.carrier) (hzc : IsCountableIn M.carrier Z)
    (hc : C ∈ M.carrier) (hs : σ ∈ C) (hn : IsName (fullPoset M spec).P σ)
    (ha : a ∈ val G σ) (has : a ∈ powersetIn (finalModel M spec hG).carrier Z) :
    ∃ α ∈ aleph2In M.carrier, Trace M spec G Z C σ a α := by
  have hz' := ground_subset M spec hG hz
  obtain ⟨ham, hsub⟩ := (mem_powersetIn hz').mp has
  obtain ⟨β, hb, τ, ht, he, hearly⟩ := appears M spec hG hAll hCH hz hzc ham hsub
  rw [← he] at ha
  obtain ⟨p, hp, hw⟩ := (truth_mem hG (trans (codes_mem _ hz) ht) (trans hc hs)
    (code_name _ hz ht) hn).mp ha
  have hc' := countablyBounded_of_regular (ground_subset M spec hG aleph2In_mem)
    (regular M spec hG hAll hCH)
    (isOrdinal_aleph2In.isTransitive _ aleph1In_mem_aleph2In omega_mem_aleph1In)
  obtain ⟨γ, hg, hd⟩ := bounded_support M spec hG hc' (hG.subset hp)
    ((mem_csIterP spec (ZFSet.mem_insert _ _)).mp (hG.subset hp)).2.2.1
  have hh : Witness M spec Z C p τ σ := ⟨hG.subset hp, ht, hs, hw⟩
  rcases (isOrdinal_aleph2In.mem hb).mem_trichotomous (isOrdinal_aleph2In.mem hg) with
    hl | rfl | hl
  · exact ⟨γ, hg, τ, ht, he,
      Early.mono M spec hearly ((isOrdinal_aleph2In.mem hg).isTransitive _ hl), p, hp, hd, hh⟩
  · exact ⟨β, hb, τ, ht, he, hearly, p, hp, hd, hh⟩
  · exact ⟨β, hb, τ, ht, he, hearly, p, hp,
      fun _ h ↦ (isOrdinal_aleph2In.mem hb).isTransitive _ hl (hd h), hh⟩

/-- A traced set belongs to the named set and to the model of the stage. -/
theorem trace_sound (hβ : β ∈ aleph2In M.carrier) (hz : Z ∈ M.carrier) (hc : C ∈ M.carrier)
    (hs : σ ∈ C) (hn : IsName (fullPoset M spec).P σ) (ht : Trace M spec G Z C σ a β)
    (has : a ⊆ Z) : a ∈ val G σ ∧ a ∈ (stage M spec hG hβ).carrier := by
  obtain ⟨τ, hτ, rfl, he, p, hp, _, hw⟩ := ht
  exact ⟨(truth_mem hG (trans (codes_mem _ hz) hτ) (trans hc hs)
    (code_name _ hz hτ) hn).mpr ⟨p, hp, hw.2.2.2⟩,
    (appears_iff M spec hG hβ hz has).mp ⟨τ, hτ, rfl, he⟩⟩

/-- For a fixed ground name, traced membership is definable inside the model of the
stage. -/
theorem trace_early_def (hβ : β ∈ aleph2In M.carrier) (hz : Z ∈ M.carrier)
    (hc : C ∈ M.carrier) (hs : σ ∈ C) :
    Definable1 (stage M spec hG hβ).carrier (fun a ↦ Trace M spec G Z C σ a β) := by
  let N := (stage M spec hG hβ).carrier
  have : TransitiveModel N := (stage M spec hG hβ).model
  have hk := generic_upTo hG hβ
  have hK : genericSet (poset M spec hβ) (upTo (S := spec) β G) ∈ N :=
    genericSet_mem_genericExtension _ hk.toIsFilter
  have he := code_eval_def (poset M spec hβ) hk (N := N) (fun _ h ↦ h) hz
  have hm := witness_def M spec (ground_stage M spec hG hβ) hz hc
  have hw : Definable2 N (fun p τ ↦ Witness M spec Z C p τ σ) :=
    (hm.reindex (fun | 0 => 1 | 1 => 2 | _ => 0)).spec (ground_stage M spec hG hβ (trans hc hs))
  refine (DefinablePred.bex_const trans
    (ground_stage M spec hG hβ (codes_mem (poset M spec hβ) hz))
    (he.and (DefinablePred.bex_const trans hK hw))).of_iff fun ρ _ ↦ ?_
  constructor
  · rintro ⟨τ, ht, ⟨_, he⟩, p, hp, hw⟩
    obtain ⟨ht', hearly⟩ := (code_iff M spec hβ hz).mp ht
    obtain ⟨hp', hpG⟩ := (mem_genericSet hk.subset).mp hp
    exact ⟨τ, ht', (early_val M spec hG hβ hz ht).symm.trans he, hearly, p, hpG,
      ((poset_iff M spec hβ).mp hp').2, hw⟩
  · rintro ⟨τ, ht, he, hearly, p, hp, hd, hw⟩
    have ht' := (code_iff M spec hβ hz).mpr ⟨ht, hearly⟩
    exact ⟨τ, ht', ⟨ht', (early_val M spec hG hβ hz ht').trans he⟩,
      p, (mem_genericSet hk.subset).mpr ⟨(poset_iff M spec hβ).mpr ⟨hw.1, hd⟩, hp⟩, hw⟩

end ForcingToolkit.CTM.StageReflect
