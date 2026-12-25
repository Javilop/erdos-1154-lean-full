import Mathlib
import E1154.Process
import E1154.Marking

/-!
# The bound within an epoch (§4.4)

At time `n`, group `ℓ`'s list holds the successes of the current epoch. If it has at
most `C_ℓ + 1` entries and the lower groups have used their budget, then the batch
argument (`marked_epoch'`) shows that it has at most `C_ℓ` entries.
-/

open Filter Finset

namespace E1154

open Erdos1154 Erdos1154.Arena

noncomputable section

open Classical in
attribute [local instance] Classical.propDecidable

set_option linter.unusedSectionVars false

theorem empty_mem_allOpts (k : ℕ) : (∅ : Opt) ∈ allOpts k := by
  unfold allOpts; simp

theorem ex_mono : Monotone ex := by
  apply monotone_nat_of_le_succ
  intro k
  show ex k ≤ 2 ^ ex k
  exact Nat.lt_two_pow_self.le

theorem Nk_mono : Monotone Nk := Nk_strictMono.monotone

theorem Bk_mono : Monotone Bk := by
  intro a b h
  unfold Bk
  exact Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right (ex_mono h))

namespace Setup

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (P : Setup I)

/-! ## Constants extracted from the hypotheses -/

def Krate : ℕ := Classical.choose P.rate

theorem rate_spec : ∀ k ≥ P.Krate, ∀ i, P.A.L i ≤ k → ∀ x, P.T.Legal x →
    2 ^ (Bk k / 2) ≤ wd k (P.T.offer (i, k) x) := Classical.choose_spec P.rate

def k0 : ℕ := Classical.choose P.avoid

theorem avoid_spec : ∀ x, P.T.Legal x → ∀ k ≥ P.k0, P.R.word (Nk k) x ∉ x (P.i₀, k) :=
  Classical.choose_spec P.avoid

/-- The conditions at group `ℓ` used in the epoch bound. -/
structure Good (ℓ : ℕ) : Prop where
  rate : P.Krate ≤ ℓ
  act : P.A.L P.i₀ ≤ ℓ
  avoid : P.k0 ≤ ℓ
  qcap : 4 * (P.cap ℓ + 1) ≤ Qk ℓ
  room : 4 * P.Jb ℓ * Hbar ℓ * (Qk ℓ * Qk ℓ) ^ (P.Pfull ℓ - 1) < 2 ^ (Bk ℓ / 2)
  cost : ∀ j ∈ P.grp ℓ, (P.meshPairs j).card < P.dm (P.bs j) ^ P.K
  sep : ∀ j ∈ P.grp ℓ, (2 : ℝ) ^ (-(P.eps * P.bs j)) / 2 ≤ 1 / 2 ^ Nk ℓ
  prec : ∀ j ∈ P.grp ℓ, Nk ℓ ≤ P.prec j

/-! ## Moves before the anchor -/

theorem mlt_anchor {ν : Move I} {k : ℕ} (h : mlt ν (P.i₀, k)) : ν.1 = P.i₀ ∧ ν.2 < k := by
  obtain ⟨i, k'⟩ := ν
  rcases h with ⟨_, _, h⟩ | ⟨_, h⟩
  · exact absurd h (not_lt.mpr (P.least i))
  · exact ⟨rfl, h⟩

theorem extend_prefix (Tn : Tables I) (ℓ : ℕ) (x : Path I)
    (hx : ∀ k < ℓ, x (P.i₀, k) ∈ Tn.offer (P.i₀, k) x) :
    ∃ x', Tn.Legal x' ∧ ∀ k < ℓ, x' (P.i₀, k) = x (P.i₀, k) := by
  let s : Set (Move I) := {μ | μ.1 = P.i₀ ∧ μ.2 < ℓ}
  obtain ⟨x', hrun, heq⟩ := extend (mlt_wf (I := I)) Tn.based Tn.nonempty s x (by
    intro μ hμ y hy
    obtain ⟨i, k⟩ := μ
    obtain ⟨hi, hk⟩ := hμ
    simp only at hi hk
    subst hi
    have : Tn.offer (P.i₀, k) y = Tn.offer (P.i₀, k) x := by
      apply deps_eq
      intro ν hν
      obtain ⟨h1, h2⟩ := P.mlt_anchor (deps_lt Tn _ ν hν)
      exact (hy ν ⟨h1, by omega⟩).symm
    rw [this]
    exact hx k hk)
  exact ⟨x', hrun, fun k hk => (heq (P.i₀, k) ⟨rfl, hk⟩).symm⟩

theorem anchor_offer_eq (Tn : Tables I) (ℓ : ℕ) (x x' : Path I)
    (h : ∀ k < ℓ, x' (P.i₀, k) = x (P.i₀, k)) :
    Tn.offer (P.i₀, ℓ) x = Tn.offer (P.i₀, ℓ) x' := by
  apply deps_eq
  intro ν hν
  obtain ⟨h1, h2⟩ := P.mlt_anchor (deps_lt Tn _ ν hν)
  obtain ⟨i, k⟩ := ν
  simp only at h1 h2
  subst h1
  exact (h k h2).symm

/-! ## Low moves and their codes -/

theorem lowFinite (k : ℕ) : {i | P.A.L i ≤ k}.Finite := by
  obtain ⟨F, hF, _⟩ := P.A.few k
  exact F.finite_toSet.subset fun i hi => hF i hi

/-- The indices activated by level `k`, as a finite set (canonical). -/
def Fk (k : ℕ) : Finset I := (P.lowFinite k).toFinset

theorem mem_Fk {k : ℕ} {i : I} : i ∈ P.Fk k ↔ P.A.L i ≤ k := (P.lowFinite k).mem_toFinset

theorem Fk_spec (k : ℕ) : (∀ i, P.A.L i ≤ k → i ∈ P.Fk k) ∧ (P.Fk k).card ≤ k + 1 := by
  obtain ⟨F, hF, hc⟩ := P.A.few k
  exact ⟨fun i hi => P.mem_Fk.mpr hi,
    (card_le_card fun i hi => hF i (P.mem_Fk.mp hi)).trans hc⟩

/-- Active moves of level `< ℓ`. -/
def lowSet (ℓ : ℕ) : Finset (Move I) :=
  (range ℓ).biUnion fun k => ((P.Fk k).filter fun i => P.A.L i ≤ k).image fun i => (i, k)

theorem mem_lowSet {ℓ : ℕ} {μ : Move I} : μ ∈ P.lowSet ℓ ↔ μ.2 < ℓ ∧ P.A.L μ.1 ≤ μ.2 := by
  obtain ⟨i, k⟩ := μ
  unfold lowSet
  simp only [mem_biUnion, mem_range, mem_image, mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk', i', ⟨_, hL⟩, rfl, rfl⟩
    exact ⟨hk', hL⟩
  · rintro ⟨hk, hL⟩
    exact ⟨k, hk, i, ⟨(P.Fk_spec k).1 i hL, hL⟩, rfl, rfl⟩

theorem card_lowSet (ℓ : ℕ) : (P.lowSet ℓ).card ≤ ℓ * ℓ := by
  unfold lowSet
  calc _ ≤ ∑ k ∈ range ℓ, (((P.Fk k).filter fun i => P.A.L i ≤ k).image fun i => (i, k)).card :=
        card_biUnion_le
    _ ≤ ∑ _k ∈ range ℓ, ℓ := by
        apply Finset.sum_le_sum
        intro k hk
        have hk := mem_range.mp hk
        calc _ ≤ ((P.Fk k).filter fun i => P.A.L i ≤ k).card := card_image_le
          _ ≤ (P.Fk k).card := card_filter_le _ _
          _ ≤ k + 1 := (P.Fk_spec k).2
          _ ≤ ℓ := hk
    _ = ℓ * ℓ := by simp

def piSet (ℓ : ℕ) : Finset (∀ μ ∈ P.lowSet ℓ, Opt) := (P.lowSet ℓ).pi fun μ => allOpts μ.2

abbrev Hc (ℓ : ℕ) : ℕ := (P.piSet ℓ).card

theorem Hc_pos (ℓ : ℕ) : 0 < P.Hc ℓ := by
  unfold Hc piSet
  rw [card_pi]
  exact Finset.prod_pos fun μ _ => card_pos.mpr ⟨∅, empty_mem_allOpts μ.2⟩

theorem Hc_le (ℓ : ℕ) : P.Hc ℓ ≤ Hbar ℓ := by
  unfold Hc piSet Hbar
  rw [card_pi, pow_mul]
  calc _ ≤ ((2 ^ Nk (ℓ - 1) + 1) ^ 2 ^ Bk (ℓ - 1)) ^ (P.lowSet ℓ).card := by
        apply Finset.prod_le_pow_card
        intro μ hμ
        have hk : μ.2 ≤ ℓ - 1 := by have := (P.mem_lowSet.mp hμ).1; omega
        calc (allOpts μ.2).card ≤ (2 ^ Nk μ.2 + 1) ^ 2 ^ Bk μ.2 := card_allOpts _
          _ ≤ (2 ^ Nk (ℓ - 1) + 1) ^ 2 ^ Bk μ.2 :=
            Nat.pow_le_pow_left (Nat.add_le_add_right
              (Nat.pow_le_pow_right (by norm_num) (Nk_mono hk)) 1) _
          _ ≤ _ := Nat.pow_le_pow_right (by positivity)
              (Nat.pow_le_pow_right (by norm_num) (Bk_mono hk))
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (P.card_lowSet ℓ)

/-- The code of the low choices. -/
def code (ℓ : ℕ) (x : Path I) : Fin (P.Hc ℓ) :=
  if h : (fun μ (_ : μ ∈ P.lowSet ℓ) => x μ) ∈ P.piSet ℓ then (P.piSet ℓ).equivFin ⟨_, h⟩
  else ⟨0, P.Hc_pos ℓ⟩

theorem code_inj (ℓ : ℕ) (x y : Path I) (hx : ∀ μ ∈ P.lowSet ℓ, x μ ∈ allOpts μ.2)
    (hy : ∀ μ ∈ P.lowSet ℓ, y μ ∈ allOpts μ.2) (h : P.code ℓ x = P.code ℓ y) :
    ∀ μ ∈ P.lowSet ℓ, x μ = y μ := by
  have hx' : (fun μ (_ : μ ∈ P.lowSet ℓ) => x μ) ∈ P.piSet ℓ := Finset.mem_pi.mpr hx
  have hy' : (fun μ (_ : μ ∈ P.lowSet ℓ) => y μ) ∈ P.piSet ℓ := Finset.mem_pi.mpr hy
  unfold code at h
  rw [dif_pos hx', dif_pos hy'] at h
  have := congrArg Subtype.val ((P.piSet ℓ).equivFin.injective h)
  intro μ hμ
  exact congrFun (congrFun this μ) hμ

theorem mem_allOpts_of_isOpt {k : ℕ} {S : Opt} (h : IsOpt k S) : S ∈ allOpts k := by
  unfold allOpts words
  refine mem_filter.mpr ⟨mem_powerset.mpr fun w hw => mem_range.mpr (h.1 w hw), h.2⟩

/-! ## The batch tables -/

variable (ℓ0 : ℕ)

def bRec (n ℓ r : ℕ) : (ℝ × ℝ) × ℕ := (P.lst ℓ0 n ℓ).getD r ((0, 0), 0)
def bY (n ℓ r : ℕ) : ℝ × ℝ := (P.bRec ℓ0 n ℓ r).1
def bT (n ℓ r : ℕ) : Tables I := P.tab ℓ0 (P.bRec ℓ0 n ℓ r).2

def bHit (n ℓ r : ℕ) (μ : Move I) (x : Path I) : Prop :=
  ¬ P.AW (P.bT ℓ0 n ℓ r) ℓ (P.bY ℓ0 n ℓ r) (fromM (P.U (P.bT ℓ0 n ℓ r) ℓ) μ) x

def bReq (n ℓ r : ℕ) (μ : Move I) (x : Path I) : Finset ℕ :=
  if μ ∈ P.U (P.bT ℓ0 n ℓ r) ℓ ∧ P.bHit ℓ0 n ℓ r μ x then
    hitReqR ℓ ((P.bT ℓ0 n ℓ r).offer μ x) (P.phi (P.bT ℓ0 n ℓ r) ℓ (P.bY ℓ0 n ℓ r) μ x)
  else ∅

def bDun (n ℓ : ℕ) (μ : Move I) (x : Path I) : Finset ℕ :=
  (range (P.lst ℓ0 n ℓ).length).biUnion fun r => P.bReq ℓ0 n ℓ r μ x

def bLeg (n ℓ : ℕ) (x : Path I) : Prop :=
  ∀ k < ℓ, x (P.i₀, k) ∈ (P.tab ℓ0 n).offer (P.i₀, k) x

def bA (n ℓ : ℕ) : Offers (Move I) (Finset ℕ) := fun μ x =>
  if μ = (P.i₀, ℓ) then
    (if P.bLeg ℓ0 n ℓ x then keep ((P.tab ℓ0 n).offer μ x) (P.bDun ℓ0 n ℓ μ x) else {words ℓ})
  else if μ.2 = ℓ then keep ((P.tab ℓ0 n).offer μ x) (P.bDun ℓ0 n ℓ μ x)
  else (P.tab ℓ0 n).offer μ x

/-- Facts about the records of the list at time `n`. -/
theorem bRec_ok (n ℓ r : ℕ) (hr : r < (P.lst ℓ0 n ℓ).length) :
    P.RecOK ℓ0 n ℓ r (P.bRec ℓ0 n ℓ r) := by
  unfold bRec
  rw [List.getD_eq_getElem _ _ hr]
  exact P.recOK ℓ0 n ℓ r hr

theorem bT_succ (n ℓ r : ℕ) (hr : r < (P.lst ℓ0 n ℓ).length) :
    P.tab ℓ0 ((P.bRec ℓ0 n ℓ r).2 + 1) = P.thin (P.bT ℓ0 n ℓ r) ℓ (P.bY ℓ0 n ℓ r) := by
  obtain ⟨_, h2, h3, h4, _, _⟩ := P.bRec_ok ℓ0 n ℓ r hr
  rw [P.tab_succ_of_suc ℓ0 _ h2, h3, h4]; rfl

theorem bT_hit (n ℓ r : ℕ) (hr : r < (P.lst ℓ0 n ℓ).length) :
    ¬ P.AvoidStart (P.bT ℓ0 n ℓ r) ℓ (P.bY ℓ0 n ℓ r) := by
  obtain ⟨_, h2, h3, h4, _, _⟩ := P.bRec_ok ℓ0 n ℓ r hr
  have := (P.pick_spec h2).2.2
  rw [h3] at this
  unfold bY bT
  rw [← h4]
  exact this

theorem bT_sub (n ℓ r : ℕ) (hr : r < (P.lst ℓ0 n ℓ).length) (μ : Move I) (x : Path I) :
    (P.tab ℓ0 n).offer μ x ⊆ (P.thin (P.bT ℓ0 n ℓ r) ℓ (P.bY ℓ0 n ℓ r)).offer μ x := by
  obtain ⟨h1, _, _, _, _, _⟩ := P.bRec_ok ℓ0 n ℓ r hr
  rw [← P.bT_succ ℓ0 n ℓ r hr]
  exact P.tab_anti ℓ0 (by omega) μ x

theorem bT_low (n ℓ r : ℕ) (hr : r < (P.lst ℓ0 n ℓ).length) (μ : Move I) (hμ : μ.2 ≤ ℓ) :
    (P.tab ℓ0 n).offer μ = (P.bT ℓ0 n ℓ r).offer μ := by
  obtain ⟨h1, _, _, _, h5, _⟩ := P.bRec_ok ℓ0 n ℓ r hr
  exact P.tab_const ℓ0 μ h1.le (fun u hu hun h => h5 u hu hun ⟨h.1, by omega⟩)

theorem bReq_sub (n ℓ r : ℕ) (μ : Move I) (x : Path I) : P.bReq ℓ0 n ℓ r μ x ⊆ words ℓ := by
  unfold bReq
  split
  · exact hitReqR_sub _ _ _
  · exact empty_subset _

theorem bDun_sub (n ℓ : ℕ) (μ : Move I) (x : Path I) : P.bDun ℓ0 n ℓ μ x ⊆ words ℓ :=
  biUnion_subset.mpr fun r _ => P.bReq_sub ℓ0 n ℓ r μ x

theorem bReq_small (n ℓ r : ℕ) (hr : r < (P.lst ℓ0 n ℓ).length) (μ : Move I) (hμ : μ.2 = ℓ)
    (x : Path I) :
    (P.bReq ℓ0 n ℓ r μ x).card * Qk ℓ + 1 ≤ wd ℓ ((P.tab ℓ0 n).offer μ x) := by
  have hw : 0 < wd ℓ ((P.tab ℓ0 n).offer μ x) := by
    have := wd_pos_offer (P.tab ℓ0 n) μ x; rw [hμ] at this; exact this
  unfold bReq
  split
  next h =>
    have hb : BoundedIn (words ℓ) ((P.bT ℓ0 n ℓ r).offer μ x) := hμ ▸ boundedIn_offer _ μ x
    have hs := (P.AW_fromM _ ℓ _ h.1 x).not.mp h.2
    rw [hμ] at hs
    have := (hit_equal_level ℓ Qk hb hs).2.1
    rw [P.bT_low ℓ0 n ℓ r hr μ hμ.le]
    omega
  next => simp; omega

theorem bDun_small (n ℓ : ℕ) (hs : 4 * (P.lst ℓ0 n ℓ).length ≤ Qk ℓ) (μ : Move I) (hμ : μ.2 = ℓ)
    (x : Path I) :
    4 * (P.bDun ℓ0 n ℓ μ x).card + 1 ≤ wd ℓ ((P.tab ℓ0 n).offer μ x) := by
  set w := wd ℓ ((P.tab ℓ0 n).offer μ x)
  set s := (P.lst ℓ0 n ℓ).length
  have hw : 0 < w := by
    have := wd_pos_offer (P.tab ℓ0 n) μ x; rw [hμ] at this; exact this
  have h1 : (P.bDun ℓ0 n ℓ μ x).card * Qk ℓ ≤ s * (w - 1) := by
    calc _ ≤ (∑ r ∈ range s, (P.bReq ℓ0 n ℓ r μ x).card) * Qk ℓ :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ r ∈ range s, (P.bReq ℓ0 n ℓ r μ x).card * Qk ℓ := Finset.sum_mul _ _ _
      _ ≤ ∑ _r ∈ range s, (w - 1) := by
          apply Finset.sum_le_sum
          intro r hr
          have := P.bReq_small ℓ0 n ℓ r (mem_range.mp hr) μ hμ x
          omega
      _ = s * (w - 1) := by simp
  have h2 : 4 * (P.bDun ℓ0 n ℓ μ x).card * Qk ℓ ≤ (w - 1) * Qk ℓ := by
    calc 4 * (P.bDun ℓ0 n ℓ μ x).card * Qk ℓ = 4 * ((P.bDun ℓ0 n ℓ μ x).card * Qk ℓ) := by ring
      _ ≤ 4 * (s * (w - 1)) := Nat.mul_le_mul_left _ h1
      _ = (4 * s) * (w - 1) := by ring
      _ ≤ Qk ℓ * (w - 1) := Nat.mul_le_mul_right _ hs
      _ = (w - 1) * Qk ℓ := by ring
  have := Nat.le_of_mul_le_mul_right h2 (Qk_pos ℓ)
  omega

theorem bA_run (n ℓ : ℕ) (x : Path I) (hx : Run (P.bA ℓ0 n ℓ) x) :
    (P.tab ℓ0 n).Legal x ∧ P.bLeg ℓ0 n ℓ x := by
  have hleg : P.bLeg ℓ0 n ℓ x := by
    intro k hk
    have h := hx (P.i₀, k)
    have hne : (P.i₀, k) ≠ (P.i₀, ℓ) := by intro he; simp at he; omega
    simpa [bA, hne, show k ≠ ℓ by omega] using h
  refine ⟨fun μ => ?_, hleg⟩
  have h := hx μ
  unfold bA at h
  split at h
  next he =>
    first
    | exact (mem_keep.mp h).1
    | (rw [if_pos hleg] at h; exact (mem_keep.mp h).1)
  next =>
    split at h
    · exact (mem_keep.mp h).1
    · exact h

theorem bA_based (n ℓ : ℕ) (μ : Move I) : Based mlt μ (P.bA ℓ0 n ℓ μ) := by
  set s := (P.lst ℓ0 n ℓ).length
  let legSet : Finset (Move I) :=
    (range ℓ).biUnion fun k => insert (P.i₀, k) (deps (P.tab ℓ0 n) (P.i₀, k))
  let S : Finset (Move I) := deps (P.tab ℓ0 n) μ ∪
    (range s).biUnion (fun r => P.before (P.bT ℓ0 n ℓ r) ℓ μ) ∪
    (if μ = (P.i₀, ℓ) then legSet else ∅)
  refine ⟨S, ?_, ?_⟩
  · intro ν hν
    rcases mem_union.mp hν with h | h
    · rcases mem_union.mp h with h | h
      · exact deps_lt _ μ ν h
      · obtain ⟨r, _, hr⟩ := mem_biUnion.mp h
        exact P.before_lt _ ℓ μ ν hr
    · split at h
      next he =>
        subst he
        obtain ⟨k, hk, hk'⟩ := mem_biUnion.mp h
        have hk := mem_range.mp hk
        rcases mem_insert.mp hk' with h' | h'
        · subst h'; exact Prod.Lex.right _ hk
        · exact mlt_trans (deps_lt _ _ ν h') (Prod.Lex.right _ hk)
      next => simp at h
  · intro x x' h
    have hoff : (P.tab ℓ0 n).offer μ x = (P.tab ℓ0 n).offer μ x' :=
      deps_eq _ μ x x' fun ν hν => h ν (mem_union_left _ (mem_union_left _ hν))
    have hreq : ∀ r ∈ range s, P.bReq ℓ0 n ℓ r μ x = P.bReq ℓ0 n ℓ r μ x' := by
      intro r hr
      have hb : ∀ ρ ∈ P.before (P.bT ℓ0 n ℓ r) ℓ μ, x ρ = x' ρ := fun ρ hρ =>
        h ρ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨r, hr, hρ⟩)))
      obtain ⟨h1, h2, h3⟩ := P.before_spec (y := P.bY ℓ0 n ℓ r) _ ℓ μ x x' hb
      have hc : (μ ∈ P.U (P.bT ℓ0 n ℓ r) ℓ ∧ P.bHit ℓ0 n ℓ r μ x) ↔
          (μ ∈ P.U (P.bT ℓ0 n ℓ r) ℓ ∧ P.bHit ℓ0 n ℓ r μ x') := by
        unfold bHit; rw [h3]
      unfold bReq
      by_cases hcx : μ ∈ P.U (P.bT ℓ0 n ℓ r) ℓ ∧ P.bHit ℓ0 n ℓ r μ x
      · rw [if_pos hcx, if_pos (hc.mp hcx), h1, h2]
      · rw [if_neg hcx, if_neg (fun h => hcx (hc.mpr h))]
    have hdun : P.bDun ℓ0 n ℓ μ x = P.bDun ℓ0 n ℓ μ x' := biUnion_congr rfl hreq
    unfold bA
    rw [hoff, hdun]
    split
    next he =>
      have hl : P.bLeg ℓ0 n ℓ x ↔ P.bLeg ℓ0 n ℓ x' := by
        have hk : ∀ k < ℓ, x (P.i₀, k) = x' (P.i₀, k) ∧
            (P.tab ℓ0 n).offer (P.i₀, k) x = (P.tab ℓ0 n).offer (P.i₀, k) x' := by
          intro k hk
          have hin : ∀ ν ∈ insert (P.i₀, k) (deps (P.tab ℓ0 n) (P.i₀, k)), x ν = x' ν := by
            intro ν hν
            apply h ν
            apply Finset.mem_union_right
            rw [if_pos he]
            exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, hν⟩
          exact ⟨hin _ (mem_insert_self _ _),
            deps_eq _ _ x x' fun ν hν => hin ν (mem_insert_of_mem hν)⟩
        unfold bLeg
        constructor
        · intro hl k hkl; rw [← (hk k hkl).1, ← (hk k hkl).2]; exact hl k hkl
        · intro hl k hkl; rw [(hk k hkl).1, (hk k hkl).2]; exact hl k hkl
      simp only [hl]
    next => rfl

/-! ## The bound -/

theorem batch (n ℓ : ℕ) (hℓ : ℓ0 ≤ ℓ) (G : P.Good ℓ)
    (hlen : (P.lst ℓ0 n ℓ).length ≤ P.cap ℓ + 1)
    (hbud : (lower (P.flog ℓ0) (ℓ - ℓ0) n).card + 1 ≤ P.Pfull ℓ) :
    (P.lst ℓ0 n ℓ).length ≤ P.cap ℓ := by
  set s := (P.lst ℓ0 n ℓ).length with hsdef
  have hsQ : 4 * s ≤ Qk ℓ := le_trans (by omega) G.qcap
  -- the norm at the (P.i₀, ℓ) on legal prefixes
  have hroom : ∀ x, P.bLeg ℓ0 n ℓ x → 4 * P.Jb ℓ * P.Hc ℓ < wd ℓ ((P.tab ℓ0 n).offer (P.i₀, ℓ) x) := by
    intro x hl
    obtain ⟨x', hx'leg, hx'eq⟩ := P.extend_prefix (P.tab ℓ0 n) ℓ x hl
    rw [P.anchor_offer_eq (P.tab ℓ0 n) ℓ x x' hx'eq]
    have hT0 : P.T.Legal x' := fun μ => P.tab_anti ℓ0 (Nat.zero_le n) μ x' (hx'leg μ)
    have hrate := P.rate_spec ℓ G.rate P.i₀ G.act x' hT0
    have hcount := P.wd_count ℓ0 (P.i₀, ℓ) x' n
    set c := (lower (P.flog ℓ0) (ℓ - ℓ0) n).card
    have hc : c ≤ P.Pfull ℓ - 1 := by omega
    have hpow : (Qk ℓ * Qk ℓ) ^ c ≤ (Qk ℓ * Qk ℓ) ^ (P.Pfull ℓ - 1) :=
      Nat.pow_le_pow_right (Nat.mul_pos (Qk_pos ℓ) (Qk_pos ℓ)) hc
    have hH := P.Hc_le ℓ
    by_contra hcon
    push Not at hcon
    have : 2 ^ (Bk ℓ / 2) < 2 ^ (Bk ℓ / 2) :=
      calc 2 ^ (Bk ℓ / 2) ≤ wd ℓ (P.T.offer (P.i₀, ℓ) x') := hrate
        _ ≤ (Qk ℓ * Qk ℓ) ^ c * wd ℓ ((P.tab ℓ0 n).offer (P.i₀, ℓ) x') := hcount
        _ ≤ (Qk ℓ * Qk ℓ) ^ (P.Pfull ℓ - 1) * (4 * P.Jb ℓ * Hbar ℓ) := by
            apply Nat.mul_le_mul hpow
            exact hcon.trans (Nat.mul_le_mul_left _ hH)
        _ = 4 * P.Jb ℓ * Hbar ℓ * (Qk ℓ * Qk ℓ) ^ (P.Pfull ℓ - 1) := by ring
        _ < _ := G.room
    exact lt_irrefl _ this
  have room : ∀ x (D : Finset ℕ), D.card ≤ 3 * P.Jb ℓ * P.Hc ℓ → D ⊆ words ℓ →
      ∃ a ∈ P.bA ℓ0 n ℓ (P.i₀, ℓ) x, D ⊆ a := by
    intro x D hD hDU
    by_cases hl : P.bLeg ℓ0 n ℓ x
    · have hw := hroom x hl
      have hdun := P.bDun_small ℓ0 n ℓ hsQ (P.i₀, ℓ) rfl x
      have hcard : (P.bDun ℓ0 n ℓ (P.i₀, ℓ) x ∪ D).card < wdU (words ℓ) ((P.tab ℓ0 n).offer (P.i₀, ℓ) x) := by
        have := card_union_le (P.bDun ℓ0 n ℓ (P.i₀, ℓ) x) D
        have e3 : 3 * P.Jb ℓ * P.Hc ℓ = 3 * (P.Jb ℓ * P.Hc ℓ) := by ring
        have e4 : 4 * P.Jb ℓ * P.Hc ℓ = 4 * (P.Jb ℓ * P.Hc ℓ) := by ring
        rw [e3] at hD
        rw [e4] at hw
        change _ < wd ℓ _
        omega
      obtain ⟨a, ha, hsub⟩ := realizeU (union_subset (P.bDun_sub ℓ0 n ℓ (P.i₀, ℓ) x) hDU) hcard
      refine ⟨a, ?_, subset_union_right.trans hsub⟩
      simp only [bA, if_pos rfl, if_pos hl]
      exact mem_keep.mpr ⟨ha, subset_union_left.trans hsub⟩
    · exact ⟨words ℓ, by simp [bA, hl], hDU⟩
  have ne : ∀ μ x, (P.bA ℓ0 n ℓ μ x).Nonempty := by
    intro μ x
    by_cases he : μ = (P.i₀, ℓ)
    · subst he
      obtain ⟨a, ha, _⟩ := room x ∅ (by simp) (empty_subset _)
      exact ⟨a, ha⟩
    · by_cases hk : μ.2 = ℓ
      · have hdun := P.bDun_small ℓ0 n ℓ hsQ μ hk x
        obtain ⟨a, ha, hsub⟩ := realizeU (P.bDun_sub ℓ0 n ℓ μ x)
          (show (P.bDun ℓ0 n ℓ μ x).card < wdU (words ℓ) ((P.tab ℓ0 n).offer μ x) by
            change _ < wd ℓ _; omega)
        refine ⟨a, ?_⟩
        simp only [bA, if_neg he, if_pos hk]
        exact mem_keep.mpr ⟨ha, hsub⟩
      · simp only [bA, if_neg he, if_neg hk]
        exact (P.tab ℓ0 n).nonempty μ x
  -- low moves
  let low : Move I → Prop := fun μ => μ.2 < ℓ ∧ P.A.L μ.1 ≤ μ.2
  have hlowA : ∀ μ x, low μ → P.bA ℓ0 n ℓ μ x = (P.tab ℓ0 n).offer μ x := by
    intro μ x hμ
    have he : μ ≠ (P.i₀, ℓ) := by intro h; rw [h] at hμ; exact lt_irrefl _ hμ.1
    simp only [bA, if_neg he, if_neg (show μ.2 ≠ ℓ by have := hμ.1; omega)]
  have inj : ∀ x y, Run (P.bA ℓ0 n ℓ) x → Run (P.bA ℓ0 n ℓ) y → P.code ℓ x = P.code ℓ y →
      ∀ μ, low μ → x μ = y μ := by
    intro x y hx hy hc μ hμ
    have hx' := (P.bA_run ℓ0 n ℓ x hx).1
    have hy' := (P.bA_run ℓ0 n ℓ y hy).1
    exact P.code_inj ℓ x y
      (fun ν _ => mem_allOpts_of_isOpt ((P.tab ℓ0 n).isOpt ν x _ (hx' ν)))
      (fun ν _ => mem_allOpts_of_isOpt ((P.tab ℓ0 n).isOpt ν y _ (hy' ν))) hc μ
      (P.mem_lowSet.mpr hμ)
  -- policies
  let selF : Finset Opt → Opt := fun F => if h : F.Nonempty then h.choose else ∅
  have hselF : ∀ F : Finset Opt, F.Nonempty → selF F ∈ F := by
    intro F hF; simp only [selF, dif_pos hF]; exact hF.choose_spec
  let policy : ↥(range s) → Move I → Path I → Opt := fun r μ x =>
    hitChoiceR ((P.tab ℓ0 n).offer μ x) (P.phi (P.bT ℓ0 n ℓ r) ℓ (P.bY ℓ0 n ℓ r) μ x) (selF ((P.tab ℓ0 n).offer μ x))
  have past : ∀ (r : ↥(range s)) μ, low μ → Based mlt μ (policy r μ) := by
    intro r μ _
    refine ⟨deps (P.tab ℓ0 n) μ ∪ P.before (P.bT ℓ0 n ℓ r) ℓ μ, ?_, ?_⟩
    · intro ν hν
      rcases mem_union.mp hν with h | h
      · exact deps_lt _ μ ν h
      · exact P.before_lt _ ℓ μ ν h
    · intro x x' h
      have hoff : (P.tab ℓ0 n).offer μ x = (P.tab ℓ0 n).offer μ x' :=
        deps_eq _ μ x x' fun ν hν => h ν (mem_union_left _ hν)
      have hphi := (P.before_spec (y := P.bY ℓ0 n ℓ r) _ ℓ μ x x'
        (fun ν hν => h ν (mem_union_right _ hν))).2.1
      simp only [policy, hoff, hphi]
  have ok : ∀ (r : ↥(range s)) μ x, low μ → policy r μ x ∈ P.bA ℓ0 n ℓ μ x := by
    intro r μ x hμ
    rw [hlowA μ x hμ]
    exact hitChoiceR_mem (hselF _ ((P.tab ℓ0 n).nonempty μ x))
  -- hits
  let yr : ℕ → ℝ × ℝ := P.bY ℓ0 n ℓ
  let hit : ℕ → Path I → Fin (P.Jb ℓ) → Prop := fun r x m =>
    (m : ℕ) ∈ P.grp ℓ ∧ HitTest P.R P.q P.C P.c (yr r) x m
  have won : ∀ (r : ↥(range s)) x, Run (P.bA ℓ0 n ℓ) x → (∀ μ, low μ → x μ = policy r μ x) →
      ∃ m, hit r.val x m := by
    rintro ⟨r, hr⟩ x hx hpol
    have hr' : r < s := mem_range.mp hr
    obtain ⟨hleg, hlB⟩ := P.bA_run ℓ0 n ℓ x hx
    have hterm := P.guarantee (P.bT ℓ0 n ℓ r) ℓ (P.bY ℓ0 n ℓ r) (P.bT_hit ℓ0 n ℓ r hr') x
      (fun μ _ => P.bT_sub ℓ0 n ℓ r hr' μ x (hleg μ))
      (by
        intro μ hμU hk hH
        have hs := (P.AW_fromM _ ℓ _ hμU x).not.mp hH
        obtain ⟨S, hS, hnS⟩ := hit_lower_level ℓ Qk hk hs
        have hF : (P.tab ℓ0 n).offer μ x = (P.bT ℓ0 n ℓ r).offer μ x := by
          rw [P.bT_low ℓ0 n ℓ r hr' μ hk.le]
        by_cases hact : P.A.L μ.1 ≤ μ.2
        · rw [hpol μ ⟨hk, hact⟩]
          show ¬ P.phi _ ℓ _ μ x (hitChoiceR ((P.tab ℓ0 n).offer μ x) _ _)
          rw [hF]
          exact (hitChoiceR_spec _ ⟨S, hS, hnS⟩).2
        · -- inactive: the family is a singleton
          push Not at hact
          have h1 : (P.T.offer (μ.1, μ.2) x).card = 1 := P.A.det μ.1 μ.2 hact x
          have hsub : (P.bT ℓ0 n ℓ r).offer μ x ⊆ P.T.offer μ x :=
            P.tab_anti ℓ0 (Nat.zero_le _) μ x
          have hxm : x μ ∈ (P.bT ℓ0 n ℓ r).offer μ x := hF ▸ hleg μ
          have hle : ((P.bT ℓ0 n ℓ r).offer μ x).card ≤ 1 := (Finset.card_le_card hsub).trans h1.le
          rw [Finset.card_le_one.mp hle (x μ) hxm S hS]
          exact hnS)
      (by
        intro μ hμU hk hH
        have hxm := hx μ
        have hD : P.bDun ℓ0 n ℓ μ x ⊆ x μ := by
          unfold bA at hxm
          split at hxm
          next he =>
            first
            | exact (mem_keep.mp hxm).2
            | (rw [if_pos hlB] at hxm; exact (mem_keep.mp hxm).2)
          next he =>
            first
            | exact (mem_keep.mp hxm).2
            | (rw [if_pos hk] at hxm; exact (mem_keep.mp hxm).2)
        have hreq : P.bReq ℓ0 n ℓ r μ x ⊆ x μ :=
          (subset_biUnion_of_mem (fun r => P.bReq ℓ0 n ℓ r μ x) hr).trans hD
        unfold bReq at hreq
        rw [if_pos ⟨hμU, hH⟩] at hreq
        exact hreq)
    obtain ⟨j, hj, hhit⟩ := hterm
    have hjJ : j < P.Jb ℓ := mem_range.mp (mem_filter.mp hj).1
    exact ⟨⟨j, hjJ⟩, hj, hhit⟩
  -- pairs and marks
  let pairs : Fin (P.Jb ℓ) → Finset (ℕ × ℕ) := fun m =>
    if (m : ℕ) ∈ P.grp ℓ then P.meshPairs m else {(0, 0)}
  let two : Fin (P.Jb ℓ) → ℕ × ℕ → ℕ → Prop := fun m a r =>
    (m : ℕ) ∈ P.grp ℓ ∧ P.two m a (yr r)
  let dd : Fin (P.Jb ℓ) → ℕ := fun m => if (m : ℕ) ∈ P.grp ℓ then P.dm (P.bs m) else 2
  have marks : ∀ m, Light (pairs m) (two m) 1 (dd m) P.K (range s) := by
    intro m j hj T hT hTK hTj
    by_cases hm : (m : ℕ) ∈ P.grp ℓ
    · have hj' : j < s := mem_range.mp hj
      set Lj := ((P.lst ℓ0 n ℓ).take j).map Prod.fst
      have hLjlen : Lj.length = j := by simp [Lj]; omega
      have hget : ∀ i < j, Lj.getD i 0 = yr i := by
        intro i hi
        simp only [Lj, yr, bY, bRec]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
        simp
      have hsurvT : survivors (pairs m) (two m) T = P.surv m Lj T := by
        unfold survivors Setup.surv
        simp only [pairs, if_pos hm]
        ext a
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha, h⟩
          refine ⟨ha, fun i hi => ?_⟩
          rw [hget i (hTj i hi)]
          exact (h i hi).2
        · rintro ⟨ha, h⟩
          refine ⟨ha, fun i hi => ⟨hm, ?_⟩⟩
          rw [← hget i (hTj i hi)]
          exact h i hi
      have hsurvI : survivors (pairs m) (two m) (insert j T) =
          (P.surv m Lj T).filter fun a => P.two m a (yr j) := by
        rw [← hsurvT]
        unfold survivors
        ext a
        simp only [Finset.mem_filter, mem_insert, forall_eq_or_imp, two]
        tauto
      obtain ⟨hlight, hY⟩ := P.light_list ℓ0 n ℓ j hj'
      have hyj : ((P.lst ℓ0 n ℓ)[j]).1 = yr j := by
        simp only [yr, bY, bRec]; rw [List.getD_eq_getElem _ _ hj']
      rw [hyj] at hlight hY
      have hTsub : T ∈ P.subs Lj.length := by
        unfold subs
        rw [hLjlen]
        exact mem_filter.mpr ⟨mem_powerset.mpr fun i hi => mem_range.mpr (hTj i hi), hTK⟩
      have hout : ∀ Qd ∈ P.Mark m (P.surv m Lj T), yr j ∉ cell2 (P.bs m) Qd := by
        intro Qd hQd hin
        apply hlight
        unfold Exc
        simp only [Set.mem_iUnion]
        exact ⟨m, hm, T, hTsub, Qd, hQd, hin⟩
      have := P.mark_prop m (P.surv m Lj T) (P.hY hY) hout
      rw [hsurvI, hsurvT]
      simp only [dd, if_pos hm, one_mul]
      exact this
    · have : survivors (pairs m) (two m) (insert j T) = ∅ := by
        unfold survivors
        ext a
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ h
        exact hm (h j (mem_insert_self _ _)).1
      rw [this]; simp
  have cost : ∀ m, 1 ^ P.K * (pairs m).card < dd m ^ P.K := by
    intro m
    rw [one_pow, one_mul]
    by_cases hm : (m : ℕ) ∈ P.grp ℓ
    · simp only [pairs, dd, if_pos hm]; exact G.cost m hm
    · simp only [pairs, dd, if_neg hm, card_singleton]
      exact Nat.one_lt_two_pow (by have := P.K_ge_two; omega)
  let word : Path I → ℕ := fun x => P.R.word (Nk ℓ) x
  let block : ℕ → Finset ℕ := fun w => (Finset.Icc (w - 1) (w + 1)).filter (· ∈ words ℓ)
  have blockU : ∀ w, block w ⊆ words ℓ := fun w a ha => (mem_filter.mp ha).2
  have size : ∀ w, (block w).card ≤ 3 := by
    intro w
    calc _ ≤ (Finset.Icc (w - 1) (w + 1)).card := card_filter_le _ _
      _ ≤ 3 := by simp; omega
  have excluded : ∀ x, Run (P.bA ℓ0 n ℓ) x → word x ∉ x (P.i₀, ℓ) := by
    intro x hx
    have hleg := (P.bA_run ℓ0 n ℓ x hx).1
    have hT0 : P.T.Legal x := fun μ => P.tab_anti ℓ0 (Nat.zero_le n) μ x (hleg μ)
    exact P.avoid_spec x hT0 ℓ G.avoid
  have mesh : ∀ x x' m, word x' ∉ block (word x) → ∃ a ∈ pairs m, ∀ i ∈ range s,
      hit i x m → hit i x' m → two m a i := by
    intro x x' m hfar
    by_cases hm : (m : ℕ) ∈ P.grp ℓ
    · refine ⟨(P.R.word (P.prec m) x, P.R.word (P.prec m) x'), ?_, ?_⟩
      · simp only [pairs, if_pos hm]
        unfold meshPairs
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ?_⟩
        · have := word_lt P.R (P.prec m) x; omega
        · have := word_lt P.R (P.prec m) x'; omega
        · have hw : P.R.word (Nk ℓ) x + 2 ≤ P.R.word (Nk ℓ) x' ∨
              P.R.word (Nk ℓ) x' + 2 ≤ P.R.word (Nk ℓ) x := by
            have h1 := word_lt P.R (Nk ℓ) x'
            by_contra hc
            push Not at hc
            apply hfar
            show P.R.word (Nk ℓ) x' ∈ (Finset.Icc (P.R.word (Nk ℓ) x - 1)
              (P.R.word (Nk ℓ) x + 1)).filter (· ∈ words ℓ)
            refine mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            exact mem_range.mpr h1
          have hsep := sep_of_words P.R (Nk ℓ) (P.prec m) (G.prec m hm) x x' hw
          have hp : (0 : ℝ) < 2 ^ P.prec m := by positivity
          calc (2 : ℝ) ^ (-(P.eps * P.bs m)) / 2 ≤ 1 / 2 ^ Nk ℓ := G.sep m hm
            _ = (2 ^ P.prec m / 2 ^ Nk ℓ) / 2 ^ P.prec m := by field_simp
            _ ≤ _ := div_le_div_of_nonneg_right hsep hp.le
      · intro i _ h1 h2
        refine ⟨hm, ?_, ?_⟩
        · have := h1.2
          rw [hitTest_iff, trunc_eq_word] at this
          exact this
        · have := h2.2
          rw [hitTest_iff, trunc_eq_word] at this
          exact this
    · refine ⟨(0, 0), by simp [pairs, hm], fun i _ h1 _ => absurd h1.1 hm⟩
  have key := marked_epoch' (mlt_wf (I := I)) (P.bA ℓ0 n ℓ) (P.bA_based ℓ0 n ℓ) ne low
    (range s) (P.code ℓ) inj (P.i₀, ℓ) (fun h => lt_irrefl _ h.1) (words ℓ) room word block blockU
    size excluded policy past ok hit won pairs two (fun _ => 1) dd marks cost mesh
  rw [card_range] at key
  calc s ≤ P.Jb ℓ ^ 3 * P.Hc ℓ ^ 2 * (P.K - 1) := key
    _ ≤ P.Jb ℓ ^ 3 * Hbar ℓ ^ 2 * (P.K - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (P.Hc_le ℓ) 2))
    _ = P.cap ℓ := rfl

end Setup

end

end E1154
