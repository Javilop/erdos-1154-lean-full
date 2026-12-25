import E1154.CTM.CodedThin
import E1154.Final

/-!
# The row code of the final tables (WP3 for WP5)

`finalT Ts ℓ₁ y` (core `Final.lean`) keeps, at a move `μ`, the options of `fSub μ x` that contain
every word of `fDun μ x`:
- `fSub` is Avoid's subfamily `avoidSubR` at the group `μ.2 ≥ ℓ₁`, when Avoid wins there (`fAW`);
- `fDun` is the union over `ℓ ∈ [ℓ₁, μ.2)` of Avoid's requirements `avoidReqR` at the groups
  `ℓ` won by Avoid.

Its row code is described here from the row code of `Ts`, the digit code, the cuts of `y`, the
line graph and the index oracles (`finalRowC_iff`), uniformly in `ℓ₁`, and the description is
uniformly arithmetical (`arith_finalRowC`). The proof follows `CodedThin`.
- The choices `avoidSubR`, `avoidReqR` are the admissible family or requirement of least code,
  so on codes they are least witnesses of arithmetical conditions (`subRC_iff`, `reqRC_iff`).
- A row at `μ` is checked on the functional pieces whose keys are the codes of
  `deps Ts μ ∪ ⋃_{ℓ ∈ [ℓ₁, μ.2]} before Ts ℓ μ` (`KeysFC`). On them the coded game of every
  group `ℓ ∈ [ℓ₁, μ.2]` computes `fAW` and `phi` (`win_good`).

Oracles: as in `CodedThin` (`0` row code of `Ts`, `1` digit code, `2`, `3` cuts of `y`, `4` line
graph, `5` order of `I` along `ι`, `6` range of `ι`).

Search record (26 Dec 2026): core `Final.lean` (`fSub`, `fReq`, `fDun`, `fOffer`, `finalT`),
`Game.lean` (`avoidSubR_eq_least`, `avoidReqR_eq_least`) and WP5's `CodedThin`, `CodedGame`,
`CodedClosure` are used as they are; the rest is new.
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154

/-! ## Least admissible codes -/

theorem fcode_empty : fcode (∅ : Finset ℕ) = 0 := by simp [fcode]

/-- `g` codes a subfamily of the family coded by `F` admissible for Avoid at level `j`, with the
values `ψ` after the options. -/
def AvSubOK (j F : ℕ) (ψ : ℕ → Prop) (g : ℕ) : Prop :=
  fdec g ⊆ fdec F ∧ (∃ w1, wd j (gdec F) = w1 ∧ ∃ w2, wd j (gdec g) = w2 ∧ w1 ≤ Qk j * w2) ∧
    ∀ s, s ∈ fdec g → ψ s

/-- Avoid's subfamily on codes: the admissible code of least value, else `F`. -/
def SubRC (j F : ℕ) (ψ : ℕ → Prop) (g : ℕ) : Prop :=
  (AvSubOK j F ψ g ∧ ∀ g', g' < g → ¬ AvSubOK j F ψ g') ∨ ((∀ g', ¬ AvSubOK j F ψ g') ∧ g = F)

/-- `d` codes a requirement at level `k` admissible for Avoid against the family coded by `F`. -/
def AvReqOK (k F : ℕ) (ψ : ℕ → Prop) (d : ℕ) : Prop :=
  (∀ w, w ∈ fdec d → w < 2 ^ Nk k) ∧
    (∃ w1, wd k (gdec F) = w1 ∧ (fdec d).card * (Qk k * Qk k) ≤ w1) ∧
    ∀ s, s ∈ fdec F → fdec d ⊆ fdec s → ψ s

/-- Avoid's requirement on codes: the admissible code of least value, else `0` (the empty
requirement). -/
def ReqRC (k F : ℕ) (ψ : ℕ → Prop) (d : ℕ) : Prop :=
  (AvReqOK k F ψ d ∧ ∀ d', d' < d → ¬ AvReqOK k F ψ d') ∨ ((∀ d', ¬ AvReqOK k F ψ d') ∧ d = 0)

section Least

variable {F : ℕ} {φ : Opt → Prop} {ψ : ℕ → Prop}

theorem avSubOK_iff (j : ℕ) (hψ : ∀ s ∈ fdec F, ψ s ↔ φ (fdec s)) (G : Finset Opt) :
    AvSubOK j F ψ (gcode G) ↔ G ⊆ gdec F ∧ AvoidSubC j Qk (gdec F) φ G := by
  unfold AvSubOK AvoidSubC
  rw [gdec_gcode, ← subset_gdec_iff]
  have hmem : ∀ s, s ∈ fdec (gcode G) ↔ fdec s ∈ G := fun s => by
    rw [← mem_gdec', gdec_gcode]
  constructor
  · rintro ⟨hs, ⟨w1, hw1, w2, hw2, hle⟩, hψG⟩
    refine ⟨hs, by rw [hw1, hw2]; exact hle, fun S hS => ?_⟩
    have h1 : fcode S ∈ fdec (gcode G) := by rw [hmem, fdec_fcode]; exact hS
    have h2 : fcode S ∈ fdec F := mem_gdec.mp (hs hS)
    have := (hψ _ h2).mp (hψG _ h1)
    rwa [fdec_fcode] at this
  · rintro ⟨hs, hle, hφG⟩
    refine ⟨hs, ⟨_, rfl, _, rfl, hle⟩, fun s hsG => ?_⟩
    have h1 : fdec s ∈ G := (hmem s).mp hsG
    exact (hψ s (mem_gdec'.mp (hs h1))).mpr (hφG _ h1)

theorem subRC_iff (j : ℕ) (hψ : ∀ s ∈ fdec F, ψ s ↔ φ (fdec s)) (g : ℕ) :
    SubRC j F ψ g ↔ gcode (avoidSubR j Qk (gdec F) φ) = g := by
  have key : ∀ g, AvSubOK j F ψ g ↔ gdec g ⊆ gdec F ∧ AvoidSubC j Qk (gdec F) φ (gdec g) :=
    fun g => by rw [← avSubOK_iff j hψ, gcode_gdec]
  unfold SubRC
  by_cases h : ∃ G ⊆ gdec F, AvoidSubC j Qk (gdec F) φ G
  · obtain ⟨G0, hG0, hc0⟩ := h
    have hne : AvSubOK j F ψ (gcode G0) := (avSubOK_iff j hψ G0).mpr ⟨hG0, hc0⟩
    have e : gcode (avoidSubR j Qk (gdec F) φ) = g ↔ avoidSubR j Qk (gdec F) φ = gdec g := by
      constructor
      · intro h'; rw [← h', gdec_gcode]
      · intro h'; rw [h', gcode_gdec]
    rw [e, avoidSubR_eq_least ⟨G0, hG0, hc0⟩]
    constructor
    · rintro (⟨hok, hmin⟩ | ⟨hno, -⟩)
      · obtain ⟨hs, hc⟩ := (key g).mp hok
        refine ⟨hs, hc, fun G' hG' hc' => ?_⟩
        rw [gcode_gdec]
        by_contra hlt
        exact hmin _ (by omega) ((avSubOK_iff j hψ G').mpr ⟨hG', hc'⟩)
      · exact absurd hne (hno _)
    · rintro ⟨hs, hc, hmin⟩
      refine Or.inl ⟨(key g).mpr ⟨hs, hc⟩, fun g' hlt hok => ?_⟩
      obtain ⟨hs', hc'⟩ := (key g').mp hok
      have := hmin _ hs' hc'
      rw [gcode_gdec, gcode_gdec] at this
      omega
  · rw [avoidSubR_neg h, gcode_gdec]
    have hno : ∀ g', ¬ AvSubOK j F ψ g' := fun g' hok => h ⟨_, (key g').mp hok⟩
    constructor
    · rintro (⟨hok, -⟩ | ⟨-, rfl⟩)
      · exact absurd hok (hno g)
      · rfl
    · rintro rfl
      exact Or.inr ⟨hno, rfl⟩

theorem avReqOK_iff (k : ℕ) (hψ : ∀ s ∈ fdec F, ψ s ↔ φ (fdec s)) (D : Finset ℕ) :
    AvReqOK k F ψ (fcode D) ↔ D ⊆ words k ∧ AvoidReqC Qk k (gdec F) φ D := by
  unfold AvReqOK AvoidReqC
  rw [fdec_fcode]
  constructor
  · rintro ⟨hw, ⟨w1, hw1, hle⟩, hψD⟩
    refine ⟨fun w h => mem_words.mpr (hw w h), by rw [hw1]; exact hle, fun S hS hDS => ?_⟩
    have h1 : fcode S ∈ fdec F := mem_gdec.mp hS
    have := (hψ _ h1).mp (hψD _ h1 (by rwa [fdec_fcode]))
    rwa [fdec_fcode] at this
  · rintro ⟨hw, hle, hφD⟩
    refine ⟨fun w h => mem_words.mp (hw h), ⟨_, rfl, hle⟩, fun s hs hds => ?_⟩
    exact (hψ s hs).mpr (hφD _ (mem_gdec'.mpr hs) hds)

theorem reqRC_iff (k : ℕ) (hψ : ∀ s ∈ fdec F, ψ s ↔ φ (fdec s)) (d : ℕ) :
    ReqRC k F ψ d ↔ fcode (avoidReqR Qk k (gdec F) φ) = d := by
  have key : ∀ d, AvReqOK k F ψ d ↔ fdec d ⊆ words k ∧ AvoidReqC Qk k (gdec F) φ (fdec d) :=
    fun d => by rw [← avReqOK_iff k hψ, fcode_fdec]
  unfold ReqRC
  by_cases h : ∃ D ⊆ words k, AvoidReqC Qk k (gdec F) φ D
  · obtain ⟨D0, hD0, hc0⟩ := h
    have hne : AvReqOK k F ψ (fcode D0) := (avReqOK_iff k hψ D0).mpr ⟨hD0, hc0⟩
    have e : fcode (avoidReqR Qk k (gdec F) φ) = d ↔ avoidReqR Qk k (gdec F) φ = fdec d := by
      constructor
      · intro h'; rw [← h', fdec_fcode]
      · intro h'; rw [h', fcode_fdec]
    rw [e, avoidReqR_eq_least ⟨D0, hD0, hc0⟩]
    constructor
    · rintro (⟨hok, hmin⟩ | ⟨hno, -⟩)
      · obtain ⟨hs, hc⟩ := (key d).mp hok
        refine ⟨hs, hc, fun D' hD' hc' => ?_⟩
        rw [fcode_fdec]
        by_contra hlt
        exact hmin _ (by omega) ((avReqOK_iff k hψ D').mpr ⟨hD', hc'⟩)
      · exact absurd hne (hno _)
    · rintro ⟨hs, hc, hmin⟩
      refine Or.inl ⟨(key d).mpr ⟨hs, hc⟩, fun d' hlt hok => ?_⟩
      obtain ⟨hs', hc'⟩ := (key d').mp hok
      have := hmin _ hs' hc'
      rw [fcode_fdec, fcode_fdec] at this
      omega
  · rw [avoidReqR_neg h, fcode_empty]
    have hno : ∀ d', ¬ AvReqOK k F ψ d' := fun d' hok => h ⟨_, (key d').mp hok⟩
    constructor
    · rintro (⟨hok, -⟩ | ⟨-, rfl⟩)
      · exact absurd hok (hno d)
      · rfl
    · rintro rfl
      exact Or.inr ⟨hno, rfl⟩

end Least

/-! ## The final tables on codes -/

/-- `m` is the `i`-th element of the sorted list `L` of the moves of the game of group `ℓ`. -/
def AtC (D : HitData) (i₀ : ℕ) (O : Oracle) (ℓ : ℕ) (L : List ℕ) (i m : ℕ) : Prop :=
  StartC D i₀ O ℓ L ∧ L[i]? = some m

/-- `fAW` on codes: the move with code `m` is in the game of group `ℓ`, and Avoid wins from it. -/
def FAWC (D : HitData) (i₀ : ℕ) (O : Oracle) (ℓ m : ℕ) (b : Asg) : Prop :=
  ∃ L i, AtC D i₀ O ℓ L i m ∧ (codedGame (leafT D) O).win (ℓ, L.drop i, b)

/-- `phi` on codes: Avoid wins the game of group `ℓ` after the selection with code `s`. -/
def PhiC (D : HitData) (i₀ : ℕ) (O : Oracle) (ℓ m : ℕ) (b : Asg) (s : ℕ) : Prop :=
  ∃ L i, AtC D i₀ O ℓ L i m ∧ (codedGame (leafT D) O).win (ℓ, L.drop (i + 1), (m, s) :: b)

/-- The code `g` of `fSub` (`F0` the code of the offer of `Ts`). -/
def SubValC (D : HitData) (i₀ : ℕ) (O : Oracle) (ℓ1 m : ℕ) (b : Asg) (F0 g : ℕ) : Prop :=
  (ℓ1 ≤ (Nat.unpair m).2 ∧ FAWC D i₀ O (Nat.unpair m).2 m b ∧
      SubRC (Nat.unpair m).2 F0 (PhiC D i₀ O (Nat.unpair m).2 m b) g) ∨
    (¬ (ℓ1 ≤ (Nat.unpair m).2 ∧ FAWC D i₀ O (Nat.unpair m).2 m b) ∧ g = F0)

/-- The code `d` of `fReq ℓ`. -/
def ReqValC (D : HitData) (i₀ : ℕ) (O : Oracle) (ℓ m : ℕ) (b : Asg) (F0 d : ℕ) : Prop :=
  (FAWC D i₀ O ℓ m b ∧ ReqRC (Nat.unpair m).2 F0 (PhiC D i₀ O ℓ m b) d) ∨
    (¬ FAWC D i₀ O ℓ m b ∧ d = 0)

/-- The word `w` belongs to `fDun`. -/
def DunC (D : HitData) (i₀ : ℕ) (O : Oracle) (ℓ1 m : ℕ) (b : Asg) (F0 w : ℕ) : Prop :=
  ∃ ℓ, ℓ1 ≤ ℓ ∧ ℓ < (Nat.unpair m).2 ∧ ∃ d, ReqValC D i₀ O ℓ m b F0 d ∧ w ∈ fdec d

/-- The coded value of the final offer at the move with code `m` and the piece `b`. -/
def FinalValC (D : HitData) (i₀ : ℕ) (O : Oracle) (ℓ1 m : ℕ) (b : Asg) (F : ℕ) : Prop :=
  ∃ F0, olook (O 0) (encode (m, b)) = F0 ∧ ∃ g, SubValC D i₀ O ℓ1 m b F0 g ∧
    ∀ s, s ∈ fdec F ↔ s ∈ fdec g ∧ ∀ w, DunC D i₀ O ℓ1 m b F0 w → w ∈ fdec s

/-- The keys of `b` are the codes of `deps Ts μ ∪ ⋃_{ℓ ∈ [ℓ₁, μ.2]} before Ts ℓ μ`. -/
def KeysFC (D : HitData) (i₀ : ℕ) (O : Oracle) (ℓ1 m : ℕ) (b : Asg) : Prop :=
  ∀ n, n ∈ b.map Prod.fst ↔ depC O m n ∨
    ∃ ℓ, ℓ1 ≤ ℓ ∧ ℓ ≤ (Nat.unpair m).2 ∧ ∃ L, StartC D i₀ O ℓ L ∧ BelowC O L m n

/-- The row code of the final tables, on codes. -/
def FinalRowC (D : HitData) (i₀ : ℕ) (O : Oracle) (ℓ1 n : ℕ) : Prop :=
  ∃ m a F, n = Nat.pair (encode (m, a)) F ∧ ValidC O m ∧
    ∀ b : Asg, Functional b → FunctionalV O (b ++ a) → KeysFC D i₀ O ℓ1 m b →
      FinalValC D i₀ O ℓ1 m b F

section Final

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (ι : I ↪ ℕ)

section Val

variable (P : Setup I) {D : HitData} (hD : D.Agrees P) (Ts : Tables I) (y : ℝ × ℝ)
  {O : Oracle} (hO0 : O 0 = rowCode ι Ts) (hO1 : O 1 = digitCode ι P.R)
  (hO2 : IsCutCode (O 2) y.1) (hO3 : IsCutCode (O 3) y.2)
  (hO4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ O 4 ↔ ((ia : ℤ) - ib) ∈ P.c n)
  (hO5 : ∀ i i' : I, Nat.pair (ι i) (ι i') ∈ O 5 ↔ i < i')
include hD hO0 hO1 hO2 hO3 hO4

/-- The coded games of group `ℓ` at a move `μ` of the game: before and after a selection. -/
theorem win_at (ℓ : ℕ) {l : List (Move I)} (hl : l.Pairwise mlt)
    (hmem : ∀ ν, ν ∈ l ↔ ν ∈ P.U Ts ℓ) {μ : Move I} {i : ℕ} (hi : l[i]? = some μ) {b : Asg}
    (hf : Functional b) {x : Path I} (hx : Cons ι b x)
    (hassign : ∀ ν ∈ P.U Ts ℓ, mlt ν μ → Assigned ι b ν)
    (hnot : ∀ ν, ¬ mlt ν μ → ¬ Assigned ι b ν) :
    ((codedGame (leafT D) O).win (ℓ, (l.map (mcode ι)).drop i, b) ↔
        P.AW Ts ℓ y (fromM (P.U Ts ℓ) μ) x) ∧
      ∀ s, (codedGame (leafT D) O).win (ℓ, (l.map (mcode ι)).drop (i + 1), (mcode ι μ, s) :: b) ↔
        P.phi Ts ℓ y μ x (fdec s) := by
  classical
  have hμb : mcode ι μ ∉ b.map Prod.fst := fun h =>
    hnot μ (mlt_irrefl _) (assigned_of_mem_keys ι h)
  have hgood1 : GoodSt ι (P.U Ts ℓ) ℓ (ℓ, (l.drop i).map (mcode ι), b) := by
    refine ⟨rfl, l.drop i, rfl, hl.drop, fun ν h => (hmem ν).mp (List.mem_of_mem_drop h),
      fun ν hν hνd => ?_, fun ν hν => hnot ν ((sorted_split hl hi ν).2.1.mp hν).2, hf⟩
    have h1 : mlt ν μ := by
      by_contra h
      exact hνd ((sorted_split hl hi ν).2.1.mpr ⟨(hmem ν).mpr hν, h⟩)
    exact hassign ν hν h1
  have hgood2 : ∀ s,
      GoodSt ι (P.U Ts ℓ) ℓ (ℓ, (l.drop (i + 1)).map (mcode ι), (mcode ι μ, s) :: b) := by
    intro s
    refine ⟨rfl, l.drop (i + 1), rfl, hl.drop, fun ν h => (hmem ν).mp (List.mem_of_mem_drop h),
      fun ν hν hνd => ?_, fun ν hν ha => ?_, functional_cons hf hμb⟩
    · by_cases he : ν = μ
      · subst he; exact ⟨s, List.mem_cons_self⟩
      · have h1 : mlt ν μ := by
          rcases mlt_total ν μ with h | h | h
          · exact h
          · exact absurd h he
          · exact absurd ((sorted_split hl hi ν).2.2.mpr ⟨(hmem ν).mpr hν, h⟩) hνd
        obtain ⟨s', hs'⟩ := hassign ν hν h1
        exact ⟨s', List.mem_cons_of_mem _ hs'⟩
    · have h2 := ((sorted_split hl hi ν).2.2.mp hν).2
      obtain ⟨s', hs'⟩ := ha
      rcases List.mem_cons.mp hs' with he | he
      · obtain ⟨h1, -⟩ := Prod.ext_iff.mp he
        rw [mcode_injective ι h1] at h2
        exact mlt_irrefl _ h2
      · exact hnot ν (mlt_asymm h2) ⟨s', he⟩
  have hfrom : (l.drop i).toFinset = fromM (P.U Ts ℓ) μ := by
    ext ν
    rw [List.mem_toFinset, (sorted_split hl hi ν).2.1, hmem, fromM, Finset.mem_filter]
  have hafter : (l.drop (i + 1)).toFinset = afterM (P.U Ts ℓ) μ := by
    ext ν
    rw [List.mem_toFinset, (sorted_split hl hi ν).2.2, hmem, afterM, Finset.mem_filter]
  refine ⟨?_, fun s => ?_⟩
  · rw [← List.map_drop, win_good ι P hD Ts ℓ y hO0 hO1 hO2 hO3 hO4 (x := x) _ _ hgood1, hfrom,
      overlay_eq_of_cons ι hx]
  · rw [← List.map_drop, win_good ι P hD Ts ℓ y hO0 hO1 hO2 hO3 hO4 (x := x) _ _ (hgood2 s),
      hafter, overlay_cons, overlay_eq_of_cons ι hx]
    unfold Setup.phi
    congr!

include hO5

theorem fawC_iff (ℓ : ℕ) {μ : Move I} {b : Asg} (hf : Functional b) {x : Path I}
    (hx : Cons ι b x) (hassign : ∀ ν ∈ P.U Ts ℓ, mlt ν μ → Assigned ι b ν)
    (hnot : ∀ ν, ¬ mlt ν μ → ¬ Assigned ι b ν) :
    FAWC D (ι P.i₀) O ℓ (mcode ι μ) b ↔ P.fAW Ts y ℓ μ x := by
  unfold FAWC AtC Setup.fAW
  constructor
  · rintro ⟨L, i, ⟨hS, hi⟩, hw⟩
    obtain ⟨l, rfl, hl, hmem⟩ := (sorted_of_startC ι P hD Ts ℓ hO0 hO1 hO5 L).mp hS
    have hi' : l[i]? = some μ := (getElem?_map_mcode ι).mp hi
    exact ⟨(hmem μ).mp (List.mem_of_getElem? hi'),
      ((win_at ι P hD Ts y hO0 hO1 hO2 hO3 hO4 ℓ hl hmem hi' hf hx hassign hnot).1).mp hw⟩
  · rintro ⟨hμU, hAW⟩
    obtain ⟨l, hl, hmem⟩ := exists_sorted (P.U Ts ℓ)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ((hmem μ).mpr hμU)
    exact ⟨l.map (mcode ι), i, ⟨(sorted_of_startC ι P hD Ts ℓ hO0 hO1 hO5 _).mpr
      ⟨l, rfl, hl, hmem⟩, (getElem?_map_mcode ι).mpr hi⟩,
      ((win_at ι P hD Ts y hO0 hO1 hO2 hO3 hO4 ℓ hl hmem hi hf hx hassign hnot).1).mpr hAW⟩

theorem phiC_iff (ℓ : ℕ) {μ : Move I} (hμU : μ ∈ P.U Ts ℓ) {b : Asg} (hf : Functional b)
    {x : Path I} (hx : Cons ι b x) (hassign : ∀ ν ∈ P.U Ts ℓ, mlt ν μ → Assigned ι b ν)
    (hnot : ∀ ν, ¬ mlt ν μ → ¬ Assigned ι b ν) (s : ℕ) :
    PhiC D (ι P.i₀) O ℓ (mcode ι μ) b s ↔ P.phi Ts ℓ y μ x (fdec s) := by
  unfold PhiC AtC
  constructor
  · rintro ⟨L, i, ⟨hS, hi⟩, hw⟩
    obtain ⟨l, rfl, hl, hmem⟩ := (sorted_of_startC ι P hD Ts ℓ hO0 hO1 hO5 L).mp hS
    have hi' : l[i]? = some μ := (getElem?_map_mcode ι).mp hi
    exact ((win_at ι P hD Ts y hO0 hO1 hO2 hO3 hO4 ℓ hl hmem hi' hf hx hassign hnot).2 s).mp hw
  · intro hφ
    obtain ⟨l, hl, hmem⟩ := exists_sorted (P.U Ts ℓ)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ((hmem μ).mpr hμU)
    exact ⟨l.map (mcode ι), i, ⟨(sorted_of_startC ι P hD Ts ℓ hO0 hO1 hO5 _).mpr
      ⟨l, rfl, hl, hmem⟩, (getElem?_map_mcode ι).mpr hi⟩,
      ((win_at ι P hD Ts y hO0 hO1 hO2 hO3 hO4 ℓ hl hmem hi hf hx hassign hnot).2 s).mpr hφ⟩

variable (ℓ1 : ℕ)

/-- **The value of the final tables on codes.** -/
theorem finalValC_iff (μ : Move I) {b : Asg} (hf : Functional b)
    (hk : KeysFC D (ι P.i₀) O ℓ1 (mcode ι μ) b) {x : Path I} (hx : Cons ι b x) (F : ℕ) :
    FinalValC D (ι P.i₀) O ℓ1 (mcode ι μ) b F ↔ gcode (P.fOffer Ts ℓ1 y μ x) = F := by
  classical
  have hnot : ∀ ν, ¬ mlt ν μ → ¬ Assigned ι b ν := by
    intro ν hν ha
    rcases (hk _).mp (mem_keys_of_assigned ι ha) with h | ⟨ℓ, -, -, L, -, -, hlt⟩
    · obtain ⟨ν', he, hd⟩ := (depC_iff ι Ts hO0 μ _).mp h
      rw [mcode_injective ι he] at hd
      exact hν (deps_lt Ts μ ν hd)
    · exact hν ((mltC_iff ι hO5 ν μ).mp hlt)
  have hassign : ∀ ℓ, ℓ1 ≤ ℓ → ℓ ≤ μ.2 → ∀ ν ∈ P.U Ts ℓ, mlt ν μ → Assigned ι b ν := by
    intro ℓ h1 h2 ν hν hlt
    obtain ⟨l, hl, hmem⟩ := exists_sorted (P.U Ts ℓ)
    refine assigned_of_mem_keys ι ((hk _).mpr (Or.inr ⟨ℓ, h1, by rw [mcode_level]; exact h2,
      l.map (mcode ι), (sorted_of_startC ι P hD Ts ℓ hO0 hO1 hO5 _).mpr ⟨l, rfl, hl, hmem⟩, ?_⟩))
    exact ⟨List.mem_map.mpr ⟨ν, (hmem ν).mpr hν, rfl⟩, (mltC_iff ι hO5 ν μ).mpr hlt⟩
  have hG : olook (O 0) (encode (mcode ι μ, b)) = gcode (Ts.offer μ x) := by
    rw [hO0]
    exact olook_rowCode_deps ι Ts hx fun ν hν => assigned_of_mem_keys ι
      ((hk _).mpr (Or.inl ((depC_iff ι Ts hO0 μ _).mpr ⟨ν, rfl, hν⟩)))
  have hfaw : ∀ ℓ, ℓ1 ≤ ℓ → ℓ ≤ μ.2 →
      (FAWC D (ι P.i₀) O ℓ (mcode ι μ) b ↔ P.fAW Ts y ℓ μ x) := fun ℓ h1 h2 =>
    fawC_iff ι P hD Ts y hO0 hO1 hO2 hO3 hO4 hO5 ℓ hf hx (hassign ℓ h1 h2) hnot
  have hphi : ∀ ℓ, ℓ1 ≤ ℓ → ℓ ≤ μ.2 → μ ∈ P.U Ts ℓ → ∀ s ∈ fdec (gcode (Ts.offer μ x)),
      (PhiC D (ι P.i₀) O ℓ (mcode ι μ) b s ↔ P.phi Ts ℓ y μ x (fdec s)) :=
    fun ℓ h1 h2 hμ s _ =>
      phiC_iff ι P hD Ts y hO0 hO1 hO2 hO3 hO4 hO5 ℓ hμ hf hx (hassign ℓ h1 h2) hnot s
  -- the subfamily
  have hsub : ∀ g, SubValC D (ι P.i₀) O ℓ1 (mcode ι μ) b (gcode (Ts.offer μ x)) g ↔
      gcode (P.fSub Ts ℓ1 y μ x) = g := by
    intro g
    unfold SubValC Setup.fSub
    rw [mcode_level]
    have hc : (ℓ1 ≤ μ.2 ∧ FAWC D (ι P.i₀) O μ.2 (mcode ι μ) b) ↔
        (ℓ1 ≤ μ.2 ∧ P.fAW Ts y μ.2 μ x) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1, (hfaw μ.2 h1 le_rfl).mp h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, (hfaw μ.2 h1 le_rfl).mpr h2⟩⟩
    by_cases hcase : ℓ1 ≤ μ.2 ∧ P.fAW Ts y μ.2 μ x
    · rw [if_pos hcase]
      have hR := subRC_iff (φ := P.phi Ts μ.2 y μ x) μ.2
        (hphi μ.2 hcase.1 le_rfl hcase.2.1) g
      rw [gdec_gcode] at hR
      constructor
      · rintro (⟨-, -, h⟩ | ⟨h, -⟩)
        · exact hR.mp h
        · exact absurd (hc.mpr hcase) h
      · intro h
        exact Or.inl ⟨hcase.1, ((hc.mpr hcase).2), hR.mpr h⟩
    · rw [if_neg hcase]
      constructor
      · rintro (⟨h1, h2, -⟩ | ⟨-, rfl⟩)
        · exact absurd (hc.mp ⟨h1, h2⟩) hcase
        · rfl
      · rintro rfl
        exact Or.inr ⟨fun h => hcase (hc.mp h), rfl⟩
  -- the requirements
  have hreq : ∀ ℓ, ℓ1 ≤ ℓ → ℓ < μ.2 → ∀ d,
      ReqValC D (ι P.i₀) O ℓ (mcode ι μ) b (gcode (Ts.offer μ x)) d ↔
        fcode (P.fReq Ts y ℓ μ x) = d := by
    intro ℓ h1 h2 d
    unfold ReqValC Setup.fReq
    rw [mcode_level, hfaw ℓ h1 h2.le]
    by_cases hcase : P.fAW Ts y ℓ μ x
    · rw [if_pos hcase]
      have hR := reqRC_iff (φ := P.phi Ts ℓ y μ x) μ.2 (hphi ℓ h1 h2.le hcase.1) d
      rw [gdec_gcode] at hR
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact hR.mp h
        · exact absurd hcase h
      · intro h
        exact Or.inl ⟨hcase, hR.mpr h⟩
    · rw [if_neg hcase, fcode_empty]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, rfl⟩)
        · exact absurd h hcase
        · rfl
      · rintro rfl
        exact Or.inr ⟨hcase, rfl⟩
  have hdun : ∀ w, DunC D (ι P.i₀) O ℓ1 (mcode ι μ) b (gcode (Ts.offer μ x)) w ↔
      w ∈ P.fDun Ts ℓ1 y μ x := by
    intro w
    unfold DunC Setup.fDun
    rw [mcode_level, Finset.mem_biUnion]
    constructor
    · rintro ⟨ℓ, h1, h2, d, hd, hw⟩
      rw [← (hreq ℓ h1 h2 d).mp hd, fdec_fcode] at hw
      exact ⟨ℓ, Finset.mem_Ico.mpr ⟨h1, h2⟩, hw⟩
    · rintro ⟨ℓ, hℓ, hw⟩
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hℓ
      exact ⟨ℓ, h1, h2, _, (hreq ℓ h1 h2 _).mpr rfl, by rw [fdec_fcode]; exact hw⟩
  have hmemS : ∀ (X : Finset Opt) s, s ∈ fdec (gcode X) ↔ fdec s ∈ X := fun X s => by
    rw [← mem_gdec', gdec_gcode]
  unfold FinalValC Setup.fOffer
  rw [gcode_eq_iff_fdec]
  constructor
  · rintro ⟨F0, hF0, g, hg, hs⟩ s
    rw [hG] at hF0
    subst hF0
    rw [← (hsub g).mp hg] at hs
    rw [hs s, hmemS, mem_keep]
    refine and_congr Iff.rfl ⟨fun h w hw => h w ((hdun w).mpr hw), fun h w hw => h ((hdun w).mp hw)⟩
  · intro h
    refine ⟨_, hG, _, (hsub _).mpr rfl, fun s => ?_⟩
    rw [h s, hmemS, mem_keep]
    exact and_congr Iff.rfl ⟨fun h w hw => h ((hdun w).mp hw), fun h w hw => h w ((hdun w).mpr hw)⟩

end Val

/-- **The row code of the final tables.** -/
theorem finalRowC_iff (P : Setup I) {D : HitData} (hD : D.Agrees P) (Ts : Tables I) (ℓ1 : ℕ)
    (y : ℝ × ℝ) (hQ : ∀ k ≥ ℓ1, 2 * k ≤ Qk k) {O : Oracle} (hO0 : O 0 = rowCode ι Ts)
    (hO1 : O 1 = digitCode ι P.R) (hO2 : IsCutCode (O 2) y.1) (hO3 : IsCutCode (O 3) y.2)
    (hO4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ O 4 ↔ ((ia : ℤ) - ib) ∈ P.c n)
    (hO5 : ∀ i i' : I, Nat.pair (ι i) (ι i') ∈ O 5 ↔ i < i')
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (n : ℕ) :
    n ∈ rowCode ι (P.finalT Ts ℓ1 y hQ) ↔ FinalRowC D (ι P.i₀) O ℓ1 n := by
  classical
  have hval := finalValC_iff ι P hD Ts y hO0 hO1 hO2 hO3 hO4 hO5 ℓ1
  constructor
  · rintro ⟨μ, a, F, rfl, h⟩
    refine ⟨mcode ι μ, a, F, rfl, (validC_iff ι hO6 _).mpr ⟨μ, rfl⟩, fun b hf hfv hk => ?_⟩
    obtain ⟨x, hx⟩ := exists_cons_of_functionalV ι hO6 hfv
    obtain ⟨hxb, hxa⟩ := (cons_append ι).mp hx
    exact (hval μ hf hk hxb F).mpr (h x hxa)
  · rintro ⟨m, a, F, rfl, hv, h⟩
    obtain ⟨μ, rfl⟩ := (validC_iff ι hO6 _).mp hv
    refine ⟨μ, a, F, rfl, fun x hx => ?_⟩
    set B := deps Ts μ ∪ (Finset.Icc ℓ1 μ.2).biUnion (fun ℓ => P.before Ts ℓ μ) with hB
    set b := restr ι x B.toList
    have hk : KeysFC D (ι P.i₀) O ℓ1 (mcode ι μ) b := by
      intro n
      have hkeys : b.map Prod.fst = B.toList.map (mcode ι) := by
        simp only [b, restr, List.map_map]
        rfl
      rw [hkeys, List.mem_map, mcode_level, depC_iff ι Ts hO0]
      simp only [Finset.mem_toList, hB, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc,
        Setup.before, Finset.mem_filter]
      constructor
      · rintro ⟨ν, (hν | ⟨ℓ, ⟨h1, h2⟩, hν | ⟨hνU, hlt⟩⟩), rfl⟩
        · exact Or.inl ⟨ν, rfl, hν⟩
        · exact Or.inl ⟨ν, rfl, hν⟩
        · obtain ⟨l, hl, hmem⟩ := exists_sorted (P.U Ts ℓ)
          exact Or.inr ⟨ℓ, h1, h2, l.map (mcode ι),
            (sorted_of_startC ι P hD Ts ℓ hO0 hO1 hO5 _).mpr ⟨l, rfl, hl, hmem⟩,
            List.mem_map.mpr ⟨ν, (hmem ν).mpr hνU, rfl⟩, (mltC_iff ι hO5 ν μ).mpr hlt⟩
      · rintro (⟨ν, rfl, hν⟩ | ⟨ℓ, h1, h2, L, hS, hn, hlt⟩)
        · exact ⟨ν, Or.inl hν, rfl⟩
        · obtain ⟨l, rfl, -, hmem⟩ := (sorted_of_startC ι P hD Ts ℓ hO0 hO1 hO5 L).mp hS
          obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp hn
          exact ⟨ν, Or.inr ⟨ℓ, ⟨h1, h2⟩, Or.inr ⟨(hmem ν).mp hν,
            (mltC_iff ι hO5 ν μ).mp hlt⟩⟩, rfl⟩
    have hxb : Cons ι b x := cons_restr ι x _
    exact (hval μ (functional_restr ι x _) hk hxb F).mp
      (h b (functional_restr ι x _) (functionalV_of_cons ι hO6 ((cons_append ι).mpr ⟨hxb, hx⟩)) hk)

end Final

/-! ## Arithmeticity -/

section Arith

theorem arith_avSubOK {β α : Type} [Primcodable β] [Primcodable α] {ψ : Oracle → α → ℕ → Prop}
    (hψ : ArithOn fun O (p : α × ℕ) => ψ O p.1 p.2) {f : β → α} {j F g : β → ℕ}
    (hf : Primrec f) (hj : Primrec j) (hF : Primrec F) (hg : Primrec g) :
    ArithOn fun O c => AvSubOK (j c) (F c) (ψ O (f c)) (g c) := by
  have hψg : ∀ {γ : Type} [Primcodable γ] {u : γ → α} {s : γ → ℕ}, Primrec u → Primrec s →
      ArithOn fun O p => ψ O (u p) (s p) := fun hu hs => hψ.comp (Primrec.pair hu hs)
  unfold AvSubOK
  refine ArithOn.and (ArithOn.fsub hg hF) (ArithOn.and ?_ ?_)
  · arith [primrec_Qk', arith_wd', hj, hF, hg]
  · arith [ArithOn.fmem, hψg, hf, hg]

theorem arith_subRC {β α : Type} [Primcodable β] [Primcodable α] {ψ : Oracle → α → ℕ → Prop}
    (hψ : ArithOn fun O (p : α × ℕ) => ψ O p.1 p.2) {f : β → α} {j F g : β → ℕ}
    (hf : Primrec f) (hj : Primrec j) (hF : Primrec F) (hg : Primrec g) :
    ArithOn fun O c => SubRC (j c) (F c) (ψ O (f c)) (g c) := by
  have hA : ∀ {γ : Type} [Primcodable γ] {f' : γ → α} {j' F' g' : γ → ℕ}, Primrec f' →
      Primrec j' → Primrec F' → Primrec g' →
      ArithOn fun O c => AvSubOK (j' c) (F' c) (ψ O (f' c)) (g' c) :=
    fun hf' hj' hF' hg' => arith_avSubOK hψ hf' hj' hF' hg'
  unfold SubRC
  arith [hA, hf, hj, hF, hg]

theorem arith_avReqOK {β α : Type} [Primcodable β] [Primcodable α] {ψ : Oracle → α → ℕ → Prop}
    (hψ : ArithOn fun O (p : α × ℕ) => ψ O p.1 p.2) {f : β → α} {k F d : β → ℕ}
    (hf : Primrec f) (hk : Primrec k) (hF : Primrec F) (hd : Primrec d) :
    ArithOn fun O c => AvReqOK (k c) (F c) (ψ O (f c)) (d c) := by
  have hψg : ∀ {γ : Type} [Primcodable γ] {u : γ → α} {s : γ → ℕ}, Primrec u → Primrec s →
      ArithOn fun O p => ψ O (u p) (s p) := fun hu hs => hψ.comp (Primrec.pair hu hs)
  unfold AvReqOK
  refine ArithOn.and ?_ (ArithOn.and ?_ ?_)
  · arith [ArithOn.fmem, primrec_pow2', primrec_Nk', hk, hd]
  · arith [primrec_card', primrec_Qk', arith_wd', hk, hF, hd]
  · arith [ArithOn.fmem, ArithOn.fsub, hψg, hf, hF, hd]

theorem arith_reqRC {β α : Type} [Primcodable β] [Primcodable α] {ψ : Oracle → α → ℕ → Prop}
    (hψ : ArithOn fun O (p : α × ℕ) => ψ O p.1 p.2) {f : β → α} {k F d : β → ℕ}
    (hf : Primrec f) (hk : Primrec k) (hF : Primrec F) (hd : Primrec d) :
    ArithOn fun O c => ReqRC (k c) (F c) (ψ O (f c)) (d c) := by
  have hA : ∀ {γ : Type} [Primcodable γ] {f' : γ → α} {k' F' d' : γ → ℕ}, Primrec f' →
      Primrec k' → Primrec F' → Primrec d' →
      ArithOn fun O c => AvReqOK (k' c) (F' c) (ψ O (f' c)) (d' c) :=
    fun hf' hk' hF' hd' => arith_avReqOK hψ hf' hk' hF' hd'
  unfold ReqRC
  arith [hA, hf, hk, hF, hd]

variable {D : HitData} (hD : D.Prim) (i₀ : ℕ)
include hD

theorem arith_startC' {γ : Type} [Primcodable γ] {f : γ → ℕ} {g : γ → List ℕ} (hf : Primrec f)
    (hg : Primrec g) : ArithOn fun O x => StartC D i₀ O (f x) (g x) :=
  (arith_startC hD i₀).comp (Primrec.pair hf hg)

theorem arith_win' {γ : Type} [Primcodable γ] {st : γ → GState} (h : Primrec st) :
    ArithOn fun O x => (codedGame (leafT D) O).win (st x) :=
  (arith_win hD).comp h

theorem arith_fawC {β : Type} [Primcodable β] {ℓ m : β → ℕ} {b : β → Asg} (hℓ : Primrec ℓ)
    (hm : Primrec m) (hb : Primrec b) : ArithOn fun O c => FAWC D i₀ O (ℓ c) (m c) (b c) := by
  have hs := @arith_startC' D hD i₀
  have hw := @arith_win' D hD
  unfold FAWC AtC
  arith [hs, hw, hℓ, hm, hb]

theorem arith_phiC {β : Type} [Primcodable β] {ℓ m s : β → ℕ} {b : β → Asg} (hℓ : Primrec ℓ)
    (hm : Primrec m) (hb : Primrec b) (hs' : Primrec s) :
    ArithOn fun O c => PhiC D i₀ O (ℓ c) (m c) (b c) (s c) := by
  have hs := @arith_startC' D hD i₀
  have hw := @arith_win' D hD
  unfold PhiC AtC
  arith [hs, hw, hℓ, hm, hb, hs']

/-- `PhiC` as a relation of `((ℓ, m, b), s)`. -/
theorem arith_phiC_pair :
    ArithOn fun O (p : (ℕ × ℕ × Asg) × ℕ) => PhiC D i₀ O p.1.1 p.1.2.1 p.1.2.2 p.2 :=
  arith_phiC hD i₀ (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd

/-- Avoid's subfamily at the level of the move, after `PhiC` (five arguments, for `arith`). -/
theorem arith_subRC_phi {β : Type} [Primcodable β] {ℓ m F0 g : β → ℕ} {b : β → Asg}
    (hℓ : Primrec ℓ) (hm : Primrec m) (hb : Primrec b) (hF0 : Primrec F0) (hg : Primrec g) :
    ArithOn fun O c =>
      SubRC (Nat.unpair (m c)).2 (F0 c) (PhiC D i₀ O (ℓ c) (m c) (b c)) (g c) :=
  arith_subRC (ψ := fun O q s => PhiC D i₀ O q.1 q.2.1 q.2.2 s) (arith_phiC_pair hD i₀)
    (f := fun c => (ℓ c, m c, b c)) (Primrec.pair hℓ (Primrec.pair hm hb))
    (Primrec.snd.comp (Primrec.unpair.comp hm)) hF0 hg

/-- Avoid's requirement at the level of the move, after `PhiC` (five arguments, for `arith`). -/
theorem arith_reqRC_phi {β : Type} [Primcodable β] {ℓ m F0 d : β → ℕ} {b : β → Asg}
    (hℓ : Primrec ℓ) (hm : Primrec m) (hb : Primrec b) (hF0 : Primrec F0) (hd : Primrec d) :
    ArithOn fun O c =>
      ReqRC (Nat.unpair (m c)).2 (F0 c) (PhiC D i₀ O (ℓ c) (m c) (b c)) (d c) :=
  arith_reqRC (ψ := fun O q s => PhiC D i₀ O q.1 q.2.1 q.2.2 s) (arith_phiC_pair hD i₀)
    (f := fun c => (ℓ c, m c, b c)) (Primrec.pair hℓ (Primrec.pair hm hb))
    (Primrec.snd.comp (Primrec.unpair.comp hm)) hF0 hd

theorem arith_subValC {β : Type} [Primcodable β] {ℓ1 m F0 g : β → ℕ} {b : β → Asg}
    (hℓ1 : Primrec ℓ1) (hm : Primrec m) (hb : Primrec b) (hF0 : Primrec F0) (hg : Primrec g) :
    ArithOn fun O c => SubValC D i₀ O (ℓ1 c) (m c) (b c) (F0 c) (g c) := by
  have hk : Primrec fun c => (Nat.unpair (m c)).2 := Primrec.snd.comp (Primrec.unpair.comp hm)
  have hc : ArithOn fun O c => ℓ1 c ≤ (Nat.unpair (m c)).2 ∧
      FAWC D i₀ O (Nat.unpair (m c)).2 (m c) (b c) :=
    (ArithOn.le hℓ1 hk).and (arith_fawC hD i₀ hk hm hb)
  unfold SubValC
  exact (hc.and (arith_subRC_phi hD i₀ hk hm hb hF0 hg)).of_iff (fun _ _ => and_assoc) |>.or
    (hc.not.and (ArithOn.eq hg hF0))

theorem arith_reqValC {β : Type} [Primcodable β] {ℓ m F0 d : β → ℕ} {b : β → Asg}
    (hℓ : Primrec ℓ) (hm : Primrec m) (hb : Primrec b) (hF0 : Primrec F0) (hd : Primrec d) :
    ArithOn fun O c => ReqValC D i₀ O (ℓ c) (m c) (b c) (F0 c) (d c) := by
  have hf := arith_fawC hD i₀ hℓ hm hb
  unfold ReqValC
  exact (hf.and (arith_reqRC_phi hD i₀ hℓ hm hb hF0 hd)).or
    (hf.not.and (ArithOn.eq hd (Primrec.const 0)))

theorem arith_dunC {β : Type} [Primcodable β] {ℓ1 m F0 w : β → ℕ} {b : β → Asg}
    (hℓ1 : Primrec ℓ1) (hm : Primrec m) (hb : Primrec b) (hF0 : Primrec F0) (hw : Primrec w) :
    ArithOn fun O c => DunC D i₀ O (ℓ1 c) (m c) (b c) (F0 c) (w c) := by
  have hk : Primrec fun c => (Nat.unpair (m c)).2 := Primrec.snd.comp (Primrec.unpair.comp hm)
  have c2 : Primrec fun q : (β × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hr : ArithOn fun O (q : (β × ℕ) × ℕ) =>
      ReqValC D i₀ O q.1.2 (m q.1.1) (b q.1.1) (F0 q.1.1) q.2 ∧ w q.1.1 ∈ fdec q.2 :=
    (arith_reqValC hD i₀ (Primrec.snd.comp Primrec.fst) (hm.comp c2) (hb.comp c2) (hF0.comp c2)
      Primrec.snd).and (ArithOn.fmem (hw.comp c2) Primrec.snd)
  have h1 : ArithOn fun O (p : β × ℕ) => ℓ1 p.1 ≤ p.2 ∧ p.2 < (Nat.unpair (m p.1)).2 ∧
      ∃ d, ReqValC D i₀ O p.2 (m p.1) (b p.1) (F0 p.1) d ∧ w p.1 ∈ fdec d :=
    (ArithOn.le (hℓ1.comp Primrec.fst) Primrec.snd).and
      ((ArithOn.lt Primrec.snd (hk.comp Primrec.fst)).and (ArithOn.ex hr))
  unfold DunC
  exact ArithOn.ex h1

theorem arith_finalValC {β : Type} [Primcodable β] {ℓ1 m F : β → ℕ} {b : β → Asg}
    (hℓ1 : Primrec ℓ1) (hm : Primrec m) (hb : Primrec b) (hF : Primrec F) :
    ArithOn fun O c => FinalValC D i₀ O (ℓ1 c) (m c) (b c) (F c) := by
  -- contexts: `p = (c, F0)`, `q = (p, g)`, `r = (q, s)`, `t = (r, w)`
  have c2 : Primrec fun q : (β × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have c3 : Primrec fun r : ((β × ℕ) × ℕ) × ℕ => r.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have c4 : Primrec fun t : (((β × ℕ) × ℕ) × ℕ) × ℕ => t.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have f4 : Primrec fun t : (((β × ℕ) × ℕ) × ℕ) × ℕ => t.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hw : ArithOn fun O (t : (((β × ℕ) × ℕ) × ℕ) × ℕ) =>
      DunC D i₀ O (ℓ1 t.1.1.1.1) (m t.1.1.1.1) (b t.1.1.1.1) t.1.1.1.2 t.2 → t.2 ∈ fdec t.1.2 :=
    (arith_dunC hD i₀ (hℓ1.comp c4) (hm.comp c4) (hb.comp c4) f4 Primrec.snd).imp
      (ArithOn.fmem Primrec.snd (Primrec.snd.comp Primrec.fst))
  have hs : ArithOn fun O (r : ((β × ℕ) × ℕ) × ℕ) =>
      (r.2 ∈ fdec (F r.1.1.1) ↔ r.2 ∈ fdec r.1.2 ∧
        ∀ w, DunC D i₀ O (ℓ1 r.1.1.1) (m r.1.1.1) (b r.1.1.1) r.1.1.2 w → w ∈ fdec r.2) :=
    (ArithOn.fmem Primrec.snd (hF.comp c3)).iff
      ((ArithOn.fmem Primrec.snd (Primrec.snd.comp Primrec.fst)).and (ArithOn.all hw))
  have hg : ArithOn fun O (q : (β × ℕ) × ℕ) =>
      SubValC D i₀ O (ℓ1 q.1.1) (m q.1.1) (b q.1.1) q.1.2 q.2 ∧ ∀ s, s ∈ fdec (F q.1.1) ↔
        s ∈ fdec q.2 ∧ ∀ w, DunC D i₀ O (ℓ1 q.1.1) (m q.1.1) (b q.1.1) q.1.2 w → w ∈ fdec s :=
    (arith_subValC hD i₀ (hℓ1.comp c2) (hm.comp c2) (hb.comp c2) (Primrec.snd.comp Primrec.fst)
      Primrec.snd).and (ArithOn.all hs)
  have h0 : ArithOn fun O (p : β × ℕ) => olook (O 0) (encode (m p.1, b p.1)) = p.2 :=
    arith_olook' (Primrec.encode.comp (Primrec.pair (hm.comp Primrec.fst) (hb.comp Primrec.fst)))
      Primrec.snd
  unfold FinalValC
  exact ArithOn.ex (h0.and (ArithOn.ex hg))

theorem arith_keysFC {β : Type} [Primcodable β] {ℓ1 m : β → ℕ} {b : β → Asg}
    (hℓ1 : Primrec ℓ1) (hm : Primrec m) (hb : Primrec b) :
    ArithOn fun O c => KeysFC D i₀ O (ℓ1 c) (m c) (b c) := by
  -- contexts: `p = (c, n)`, `q = (p, ℓ)`, `r = (q, L)`
  have hk : Primrec fun c => (Nat.unpair (m c)).2 := Primrec.snd.comp (Primrec.unpair.comp hm)
  have hm0 : Primrec fun a : Asg => a.map Prod.fst :=
    Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd)
  have c2 : Primrec fun q : (β × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have c3 : Primrec fun r : ((β × ℕ) × ℕ) × List ℕ => r.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have n3 : Primrec fun r : ((β × ℕ) × ℕ) × List ℕ => r.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hL : ArithOn fun O (r : ((β × ℕ) × ℕ) × List ℕ) =>
      StartC D i₀ O r.1.2 r.2 ∧ BelowC O r.2 (m r.1.1.1) r.1.1.2 :=
    ((arith_startC hD i₀).comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).and
      ((ArithOn.listMem n3 Primrec.snd).and (arith_mltC.comp (Primrec.pair n3 (hm.comp c3))))
  have hℓ : ArithOn fun O (q : (β × ℕ) × ℕ) => ℓ1 q.1.1 ≤ q.2 ∧
      q.2 ≤ (Nat.unpair (m q.1.1)).2 ∧
        ∃ L, StartC D i₀ O q.2 L ∧ BelowC O L (m q.1.1) q.1.2 :=
    (ArithOn.le (hℓ1.comp c2) Primrec.snd).and
      ((ArithOn.le Primrec.snd (hk.comp c2)).and (ArithOn.ex hL))
  have hn : ArithOn fun O (p : β × ℕ) => (p.2 ∈ (b p.1).map Prod.fst ↔ depC O (m p.1) p.2 ∨
      ∃ ℓ, ℓ1 p.1 ≤ ℓ ∧ ℓ ≤ (Nat.unpair (m p.1)).2 ∧
        ∃ L, StartC D i₀ O ℓ L ∧ BelowC O L (m p.1) p.2) :=
    (ArithOn.listMem Primrec.snd (hm0.comp (hb.comp Primrec.fst))).iff
      ((arith_depC.comp (Primrec.pair (hm.comp Primrec.fst) Primrec.snd)).or (ArithOn.ex hℓ))
  unfold KeysFC
  exact ArithOn.all hn

theorem arith_finalRowC : ArithOn fun O (p : ℕ × ℕ) => FinalRowC D i₀ O p.1 p.2 := by
  -- contexts: `q1 = (p, m)`, `q2 = (q1, a)`, `q3 = (q2, F)`, `q4 = (q3, b)`
  have hb4 : Primrec fun q : ((((ℕ × ℕ) × ℕ) × Asg) × ℕ) × Asg => q.2 := Primrec.snd
  have hl4 : Primrec fun q : ((((ℕ × ℕ) × ℕ) × Asg) × ℕ) × Asg => q.1.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hm4 : Primrec fun q : ((((ℕ × ℕ) × ℕ) × Asg) × ℕ) × Asg => q.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have ha4 : Primrec fun q : ((((ℕ × ℕ) × ℕ) × Asg) × ℕ) × Asg => q.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hF4 : Primrec fun q : ((((ℕ × ℕ) × ℕ) × Asg) × ℕ) × Asg => q.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hn3 : Primrec fun q : (((ℕ × ℕ) × ℕ) × Asg) × ℕ => q.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hm3 : Primrec fun q : (((ℕ × ℕ) × ℕ) × Asg) × ℕ => q.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ha3 : Primrec fun q : (((ℕ × ℕ) × ℕ) × Asg) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have hF3 : Primrec fun q : (((ℕ × ℕ) × ℕ) × Asg) × ℕ => q.2 := Primrec.snd
  have hB : ArithOn fun O (q : ((((ℕ × ℕ) × ℕ) × Asg) × ℕ) × Asg) =>
      Functional q.2 → FunctionalV O (q.2 ++ q.1.1.2) →
        KeysFC D i₀ O q.1.1.1.1.1 q.1.1.1.2 q.2 →
          FinalValC D i₀ O q.1.1.1.1.1 q.1.1.1.2 q.2 q.1.2 :=
    (arith_functional.comp hb4).imp ((arith_functionalV.comp
      (Primrec.list_append.comp hb4 ha4)).imp ((arith_keysFC hD i₀ hl4 hm4 hb4).imp
        (arith_finalValC hD i₀ hl4 hm4 hb4 hF4)))
  have hF : ArithOn fun O (q : (((ℕ × ℕ) × ℕ) × Asg) × ℕ) =>
      q.1.1.1.2 = Nat.pair (encode (q.1.1.2, q.1.2)) q.2 ∧ ValidC O q.1.1.2 ∧
        ∀ b : Asg, Functional b → FunctionalV O (b ++ q.1.2) →
          KeysFC D i₀ O q.1.1.1.1 q.1.1.2 b → FinalValC D i₀ O q.1.1.1.1 q.1.1.2 b q.2 :=
    (ArithOn.eq hn3 (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.pair hm3 ha3)) hF3)).and
      ((arith_validC.comp hm3).and (ArithOn.all hB))
  unfold FinalRowC
  exact ArithOn.ex (ArithOn.ex (ArithOn.ex hF))

end Arith

end E1154.CTM
