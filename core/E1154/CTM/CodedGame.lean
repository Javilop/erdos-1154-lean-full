import E1154.CTM.ArithGame
import E1154.CTM.RowCode
import E1154.Setup

/-!
# The game of one group, on codes (WP5)

The game `avoidWin` of §4.2 is played on the moves of a finite closed set `U`, in the order
`mlt`, with the offers of a table system and a terminal test. Here it is played on codes: a state
is the group `ℓ`, the list of codes of the moves still to play, and the coded piece of the path
played so far. The offers are read in the row code of the tables (oracle `0`), and the terminal
test is a relation `leafC` on coded pieces (the hit test, coded in `CodedTest.lean`).

* `avoidGame`: `avoidWin` as a `FinGame` with options coded by `fcode` (`avoidWin_iff_win`);
* `codedGame`: the game on codes; its components are arithmetical (`arithGame_codedGame`), so its
  value is arithmetical in the oracles (`ArithGame.win`);
* `codedGame_win_iff`: the two games have the same values, from any good start.

Search record: see `FinGame.lean` and `ArithGame.lean`. The game itself is core `Game.lean`.
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154 Erdos1154.Arena

/-! ## Local congruence of one step -/

theorem stepAvoid_congr_on {j : ℕ} {Q : ℕ → ℕ} {k : ℕ} {F : Finset Opt} {φ ψ : Opt → Prop}
    (h : ∀ S ∈ F, (φ S ↔ ψ S)) : stepAvoid j Q k F φ ↔ stepAvoid j Q k F ψ := by
  unfold stepAvoid
  split_ifs
  · exact ⟨fun h' S hS => (h S hS).mp (h' S hS), fun h' S hS => (h S hS).mpr (h' S hS)⟩
  · constructor
    · rintro ⟨G, hG, hw, hφ⟩; exact ⟨G, hG, hw, fun S hS => (h S (hG hS)).mp (hφ S hS)⟩
    · rintro ⟨G, hG, hw, hφ⟩; exact ⟨G, hG, hw, fun S hS => (h S (hG hS)).mpr (hφ S hS)⟩
  · constructor
    · rintro ⟨D, hD, hw, hφ⟩; exact ⟨D, hD, hw, fun S hS hDS => (h S hS).mp (hφ S hS hDS)⟩
    · rintro ⟨D, hD, hw, hφ⟩; exact ⟨D, hD, hw, fun S hS hDS => (h S hS).mpr (hφ S hS hDS)⟩

/-! ## Arithmetical form of one step -/

theorem primrec_Qk : Primrec Qk :=
  primrec_pow2.comp (primrec_pow2.comp (Primrec.nat_div.comp primrec_ex (Primrec.const 4)))

theorem primrec_Qk' {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => Qk (f a) :=
  primrec_Qk.comp hf

theorem arith_wd' {α : Type*} [Primcodable α] {k F w : α → ℕ} (hk : Primrec k) (hF : Primrec F)
    (hw : Primrec w) : ArithOn fun _ a => wd (k a) (gdec (F a)) = w a :=
  ArithOn.of_iff (R := fun _ a => wd (k a, F a, w a).1 (gdec (k a, F a, w a).2.1) = (k a, F a, w a).2.2)
    (arith_wd.comp (Primrec.pair hk (Primrec.pair hF hw))) fun _ _ => Iff.rfl

theorem gcode_gdec (n : ℕ) : gcode (gdec n) = n := by
  rw [gcode, gdec, Finset.image_image]
  have : fcode ∘ fdec = id := funext fcode_fdec
  rw [this, Finset.image_id, fcode_fdec]

/-- Families included in a coded family are the decoded subsets of its code. -/
theorem subset_gdec_iff {G : Finset Opt} {n : ℕ} : G ⊆ gdec n ↔ fdec (gcode G) ⊆ fdec n := by
  rw [gcode, fdec_fcode]
  simp only [Finset.subset_iff, Finset.mem_image, mem_gdec]
  constructor
  · rintro h _ ⟨S, hS, rfl⟩; exact h hS
  · intro h S hS; exact h ⟨S, hS, rfl⟩

/-- **One step of the game is arithmetical** in the code of the offered family, when the values
after the options are. -/
theorem arith_stepAvoid {α : Type*} [Primcodable α] {j k F : α → ℕ} (hj : Primrec j)
    (hk : Primrec k) (hF : Primrec F) {ψ : Oracle → α → ℕ → Prop}
    (hψ : ArithOn fun O (p : α × ℕ) => ψ O p.1 p.2) :
    ArithOn fun O a => stepAvoid (j a) Qk (k a) (gdec (F a)) (fun S => ψ O a (fcode S)) := by
  have hψ' : ∀ {f : α × ℕ → α} {s : α × ℕ → ℕ}, Primrec f → Primrec s →
      ArithOn fun O p => ψ O (f p) (s p) := fun hf hs => hψ.comp (Primrec.pair hf hs)
  have hψ'' : ∀ {f : (α × ℕ) × ℕ → α} {s : (α × ℕ) × ℕ → ℕ}, Primrec f → Primrec s →
      ArithOn fun O p => ψ O (f p) (s p) := fun hf hs => hψ.comp (Primrec.pair hf hs)
  have h1 : ArithOn fun O a => k a < j a ∧ ∀ s, s ∈ fdec (F a) → ψ O a s := by
    arith [ArithOn.fmem, hψ', hj, hk, hF]
  have h2 : ArithOn fun O a => k a = j a ∧ ∃ g, fdec g ⊆ fdec (F a) ∧
      (∃ w1, wd (j a) (gdec (F a)) = w1 ∧ ∃ w2, wd (j a) (gdec g) = w2 ∧ w1 ≤ Qk (j a) * w2) ∧
      ∀ s, s ∈ fdec g → ψ O a s := by
    refine ArithOn.and (by arith [hj, hk]) (ArithOn.ex (ArithOn.and (by arith [ArithOn.fsub, hF])
      (ArithOn.and ?_ (by arith [ArithOn.fmem, hψ''])))) 
    arith [primrec_Qk', arith_wd', hj, hF]
  have h3 : ArithOn fun O a => j a < k a ∧ ∃ d, (∀ w, w ∈ fdec d → w < 2 ^ Nk (k a)) ∧
      (∃ w1, wd (k a) (gdec (F a)) = w1 ∧ (fdec d).card * (Qk (k a) * Qk (k a)) ≤ w1) ∧
      ∀ s, s ∈ fdec (F a) → fdec d ⊆ fdec s → ψ O a s := by
    refine ArithOn.and (by arith [hj, hk]) (ArithOn.ex (ArithOn.and
      (by arith [ArithOn.fmem, primrec_pow2', primrec_Nk', hk]) (ArithOn.and ?_
        (by arith [ArithOn.fmem, ArithOn.fsub, hψ'', hF]))))
    arith [primrec_card', primrec_Qk', arith_wd', hk, hF]
  have hc := h1.or (h2.or h3)
  refine hc.of_iff fun O a => ?_
  unfold stepAvoid
  rcases lt_trichotomy (k a) (j a) with hlt | heq | hgt
  · rw [if_pos hlt]
    simp only [hlt, true_and, hlt.ne, false_and, or_false, not_lt.mpr hlt.le]
    constructor
    · intro h S hS; exact h _ (mem_gdec.mp hS)
    · intro h s hs; simpa [fcode_fdec] using h (fdec s) (mem_gdec'.mpr hs)
  · rw [if_neg (by omega), if_pos heq]
    simp only [heq, lt_irrefl, false_and, true_and, false_or, or_false]
    constructor
    · rintro ⟨g, hg, ⟨w1, hw1, w2, hw2, hle⟩, hψg⟩
      refine ⟨gdec g, by rw [subset_gdec_iff, gcode_gdec]; exact hg, by rw [hw1, hw2]; exact hle,
        fun S hS => hψg _ (mem_gdec.mp hS)⟩
    · rintro ⟨G, hG, hle, hψG⟩
      refine ⟨gcode G, subset_gdec_iff.mp hG, ⟨_, rfl, _, by rw [gdec_gcode], hle⟩,
        fun s hs => ?_⟩
      have : fdec s ∈ G := by rw [← gdec_gcode G]; exact mem_gdec'.mpr hs
      simpa [fcode_fdec] using hψG _ this
  · rw [if_neg (by omega), if_neg (by omega)]
    simp only [hgt, true_and, not_lt.mpr hgt.le, false_and, hgt.ne', false_or]
    constructor
    · rintro ⟨d, hd, ⟨w1, hw1, hle⟩, hψd⟩
      refine ⟨fdec d, fun w hw => mem_words.mpr (hd w hw), by rw [hw1]; exact hle,
        fun S hS hDS => ?_⟩
      exact hψd _ (mem_gdec.mp hS) (by rw [fdec_fcode]; exact hDS)
    · rintro ⟨D, hD, hle, hψD⟩
      refine ⟨fcode D, fun w hw => mem_words.mp (hD (by rwa [fdec_fcode] at hw)),
        ⟨_, rfl, by rw [fdec_fcode]; exact hle⟩, fun s hs hds => ?_⟩
      rw [fdec_fcode] at hds
      simpa [fcode_fdec] using hψD (fdec s) (mem_gdec'.mpr hs) hds

/-! ## The game `avoidWin` as a finite game -/

section Ambient

variable {I : Type} [LinearOrder I] [WellFoundedLT I]
  (A : Move I → Path I → Finset Opt) (j : ℕ) (Q : ℕ → ℕ) (term : Path I → Prop)

/-- `avoidWin` as a finite game, with options coded by `fcode`. -/
noncomputable def avoidGame : FinGame (Finset (Move I) × Path I) ℕ where
  done b := ¬ b.1.Nonempty
  leaf b := ¬ term b.2
  opts b := if h : b.1.Nonempty then (A (minMove b.1 h) b.2).image fcode else ∅
  ext b s := if h : b.1.Nonempty then
    (b.1.erase (minMove b.1 h), Function.update b.2 (minMove b.1 h) (fdec s)) else b
  step b φ := if h : b.1.Nonempty then
    stepAvoid j Q (minMove b.1 h).2 (A (minMove b.1 h) b.2) (fun S => φ (fcode S)) else True
  rank b := b.1.card
  rank_ext b s hd := by
    simp only [not_not] at hd
    simp only [dif_pos hd]
    exact Finset.card_erase_lt_of_mem (minMove_mem _ hd)
  step_congr b φ ψ h := by
    by_cases hd : b.1.Nonempty
    · simp only [dif_pos hd] at h ⊢
      exact stepAvoid_congr_on fun S hS => h _ (Finset.mem_image_of_mem _ hS)
    · simp only [dif_neg hd]

theorem avoidWin_iff_win (V : Finset (Move I)) (x : Path I) :
    avoidWin A j Q term V x ↔ (avoidGame A j Q term).win (V, x) := by
  induction h : V.card using Nat.strong_induction_on generalizing V x with
  | _ n ih =>
    by_cases hV : V.Nonempty
    · have hd : ¬ (avoidGame A j Q term).done (V, x) := fun h' => h' hV
      rw [avoidWin_of_nonempty A j Q term V hV, (avoidGame A j Q term).win_step hd]
      show _ ↔ (if h : V.Nonempty then stepAvoid j Q (minMove V h).2 (A (minMove V h) x)
        (fun S => (avoidGame A j Q term).win ((avoidGame A j Q term).ext (V, x) (fcode S)))
        else True)
      rw [dif_pos hV]
      apply stepAvoid_congr
      intro S
      have hext : (avoidGame A j Q term).ext (V, x) (fcode S) =
          (V.erase (minMove V hV), Function.update x (minMove V hV) S) := by
        show (if h : V.Nonempty then _ else _) = _
        rw [dif_pos hV, fdec_fcode]
      rw [hext]
      convert ih _ (h ▸ Finset.card_erase_lt_of_mem (minMove_mem V hV)) _
        (Function.update x (minMove V hV) S) rfl using 3
    · have hd : (avoidGame A j Q term).done (V, x) := hV
      rw [(avoidGame A j Q term).win_done hd, Finset.not_nonempty_iff_eq_empty.mp hV,
        avoidWin_empty]
      rfl

end Ambient

/-! ## The game on codes -/

/-- States of the game on codes: group, codes of the moves still to play, coded piece. -/
abbrev GState := ℕ × List ℕ × Asg

/-- Options at a coded state: the code of the offered family, read in the row code (oracle `0`). -/
noncomputable def gOpts (O : Oracle) (b : GState) : Finset ℕ :=
  match b.2.1 with
  | [] => ∅
  | m :: _ => fdec (olook (O 0) (encode (m, b.2.2)))

/-- The coded state after an option. -/
def gExt (b : GState) (s : ℕ) : GState :=
  match b.2.1 with
  | [] => b
  | m :: rest => (b.1, rest, (m, s) :: b.2.2)

/-- One step of the game on codes. -/
noncomputable def gStep (O : Oracle) (b : GState) (φ : ℕ → Prop) : Prop :=
  match b.2.1 with
  | [] => True
  | m :: _ => stepAvoid b.1 Qk (Nat.unpair m).2 (gdec (olook (O 0) (encode (m, b.2.2))))
      (fun S => φ (fcode S))

/-- The game of a group on codes, with terminal test `leafC`. -/
noncomputable def codedGame (leafC : Oracle → ℕ → Asg → Prop) (O : Oracle) : FinGame GState ℕ where
  done b := b.2.1 = []
  leaf b := leafC O b.1 b.2.2
  opts := gOpts O
  ext := gExt
  step := gStep O
  rank b := b.2.1.length
  rank_ext b s hd := by
    obtain ⟨ℓ, l, a⟩ := b
    cases l with
    | nil => exact absurd rfl hd
    | cons m rest => simp [gExt]
  step_congr b φ ψ h := by
    obtain ⟨ℓ, l, a⟩ := b
    cases l with
    | nil => simp [gStep]
    | cons m rest =>
      simp only [gStep, gOpts] at h ⊢
      exact stepAvoid_congr_on fun S hS => h _ (mem_gdec.mp hS)

variable {leafC : Oracle → ℕ → Asg → Prop}

/-- **The components of the game on codes are arithmetical** in the oracles, when the terminal
test is. -/
theorem arithGame_codedGame (hleaf : ArithOn fun O (p : ℕ × Asg) => leafC O p.1 p.2) :
    ArithGame (codedGame leafC) := by
  have hl : ∀ {f : GState → ℕ} {a : GState → Asg}, Primrec f → Primrec a →
      ArithOn fun O b => leafC O (f b) (a b) := fun hf ha => hleaf.comp (Primrec.pair hf ha)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ArithOn fun _ (b : GState) => b.2.1 = []
    arith
  · show ArithOn fun O (b : GState) => leafC O b.1 b.2.2
    arith [hl]
  · have h : ArithOn fun O (p : GState × ℕ) => ∃ m, ∃ rest : List ℕ, p.1.2.1 = m :: rest ∧
        ∃ F, olook (O 0) (encode (m, p.1.2.2)) = F ∧ p.2 ∈ fdec F := by
      arith [arith_olook', ArithOn.fmem]
    refine h.of_iff fun O p => ?_
    obtain ⟨⟨ℓ, l, a⟩, s⟩ := p
    cases l with
    | nil => simp [codedGame, gOpts]
    | cons m rest => simp [codedGame, gOpts]
  · have h : ArithOn fun _ (p : GState × ℕ × GState) => (p.1.2.1 = [] ∧ p.2.2 = p.1) ∨
        ∃ m, ∃ rest : List ℕ, p.1.2.1 = m :: rest ∧ p.2.2 = (p.1.1, rest, (m, p.2.1) :: p.1.2.2) := by
      arith
    refine h.of_iff fun O p => ?_
    obtain ⟨⟨ℓ, l, a⟩, s, c⟩ := p
    cases l with
    | nil => simp [codedGame, gExt, eq_comm]
    | cons m rest => simp [codedGame, gExt, eq_comm]
  · have hψ : ArithOn fun _ (p : ((GState × List GState) × ℕ × List ℕ × ℕ) × ℕ) =>
        (p.1.1.1.1, p.1.2.2.1, (p.1.2.1, p.2) :: p.1.1.1.2.2) ∈ p.1.1.2 := by
      arith
    have hs := arith_stepAvoid (α := (GState × List GState) × ℕ × List ℕ × ℕ)
      (j := fun q => q.1.1.1) (k := fun q => (Nat.unpair q.2.1).2) (F := fun q => q.2.2.2)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (ψ := fun _ q s => (q.1.1.1, q.2.2.1, (q.2.1, s) :: q.1.1.2.2) ∈ q.1.2) hψ
    have h : ArithOn fun O (p : GState × List GState) => p.1.2.1 = [] ∨
        ∃ m, ∃ rest : List ℕ, p.1.2.1 = m :: rest ∧ ∃ F, olook (O 0) (encode (m, p.1.2.2)) = F ∧
          stepAvoid p.1.1 Qk (Nat.unpair m).2 (gdec F)
            (fun S => (p.1.1, rest, (m, fcode S) :: p.1.2.2) ∈ p.2) := by
      refine ArithOn.or (by arith) (ArithOn.ex (ArithOn.ex (ArithOn.and (by arith)
        (ArithOn.ex (ArithOn.and (by arith [arith_olook']) ?_)))))
      exact (hs.comp (f := fun (q : (((GState × List GState) × ℕ) × List ℕ) × ℕ) =>
        (q.1.1.1, q.1.1.2, q.1.2, q.2)) (by arith)).of_iff fun _ _ => Iff.rfl
    refine h.of_iff fun O p => ?_
    obtain ⟨⟨ℓ, l, a⟩, L⟩ := p
    cases l with
    | nil => simp [codedGame, gStep]
    | cons m rest => simp [codedGame, gStep, gExt]

/-! ## Simulation of `avoidWin` by the game on codes -/

section Simulation

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (ι : I ↪ ℕ)

/-- The value attached to a move code in a coded piece (first occurrence). -/
def alook (m : ℕ) : Asg → Option ℕ
  | [] => none
  | p :: t => if p.1 = m then some p.2 else alook m t

theorem alook_mem {m s : ℕ} {a : Asg} (h : alook m a = some s) : (m, s) ∈ a := by
  induction a with
  | nil => simp [alook] at h
  | cons p t ih =>
    unfold alook at h
    split_ifs at h with hp
    · cases h; simp [← hp]
    · exact List.mem_cons_of_mem _ (ih h)

theorem alook_isSome {m s : ℕ} {a : Asg} (h : (m, s) ∈ a) : ∃ s', alook m a = some s' := by
  induction a with
  | nil => simp at h
  | cons p t ih =>
    unfold alook
    split_ifs with hp
    · exact ⟨_, rfl⟩
    · rcases List.mem_cons.mp h with h | h
      · exact absurd (by rw [← h]) hp
      · exact ih h

/-- The path given by a coded piece on top of a base path. -/
def overlay (x₀ : Path I) (a : Asg) : Path I := fun μ =>
  match alook (mcode ι μ) a with
  | some s => fdec s
  | none => x₀ μ

/-- A coded piece is functional: no move gets two values. -/
def Functional (a : Asg) : Prop := ∀ p ∈ a, ∀ q ∈ a, p.1 = q.1 → p.2 = q.2

theorem cons_overlay {x₀ : Path I} {a : Asg} (hf : Functional a) : Cons ι a (overlay ι x₀ a) := by
  intro p hp μ hμ
  obtain ⟨s, hs⟩ := alook_isSome (m := mcode ι μ) (s := p.2) (by rw [hμ]; exact hp)
  have hm := alook_mem hs
  unfold overlay
  rw [hs, fcode_fdec]
  exact hf _ hm _ hp hμ

theorem overlay_cons (x₀ : Path I) (a : Asg) (μ : Move I) (s : ℕ) :
    overlay ι x₀ ((mcode ι μ, s) :: a) = Function.update (overlay ι x₀ a) μ (fdec s) := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [overlay, alook]
  · have : ¬ mcode ι μ = mcode ι ν := fun e => h (mcode_injective ι e).symm
    simp [overlay, alook, this, Function.update_of_ne h]

theorem overlay_nil (x₀ : Path I) : overlay ι x₀ [] = x₀ := rfl

theorem overlay_restr (x : Path I) (l : List (Move I)) : overlay ι x (restr ι x l) = x := by
  funext μ
  unfold overlay
  cases h : alook (mcode ι μ) (restr ι x l) with
  | none => rfl
  | some s =>
    obtain ⟨ν, -, he⟩ := List.mem_map.mp (alook_mem h)
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.mp he
    rw [mcode_injective ι h1]
    simp [fdec_fcode]

theorem functional_restr (x : Path I) (l : List (Move I)) : Functional (restr ι x l) := by
  intro p hp q hq he
  obtain ⟨μ, -, rfl⟩ := List.mem_map.mp hp
  obtain ⟨ν, -, rfl⟩ := List.mem_map.mp hq
  rw [mcode_injective ι he]

/-- Good coded states for the simulation of the game on `U` at group `ℓ`. -/
def GoodSt (U : Finset (Move I)) (ℓ : ℕ) (b : GState) : Prop :=
  b.1 = ℓ ∧ ∃ l : List (Move I), b.2.1 = l.map (mcode ι) ∧ l.Pairwise mlt ∧ (∀ μ ∈ l, μ ∈ U) ∧
    (∀ μ ∈ U, μ ∉ l → Assigned ι b.2.2 μ) ∧ (∀ μ ∈ l, ¬ Assigned ι b.2.2 μ) ∧ Functional b.2.2

theorem filter_map_mcode {U : Finset (Move I)} {l : List (Move I)} (hl : ∀ μ ∈ l, μ ∈ U) :
    U.filter (fun μ => mcode ι μ ∈ l.map (mcode ι)) = l.toFinset := by
  ext μ
  simp only [Finset.mem_filter, List.mem_map, List.mem_toFinset]
  constructor
  · rintro ⟨-, ν, hν, he⟩; rwa [← mcode_injective ι he]
  · intro h; exact ⟨hl μ h, μ, h, rfl⟩

theorem minMove_cons {μ : Move I} {rest : List (Move I)} (hl : (μ :: rest).Pairwise mlt)
    (h : (μ :: rest).toFinset.Nonempty) : minMove (μ :: rest).toFinset h = μ := by
  have hμ : μ ∈ (μ :: rest).toFinset := by simp
  have h1 := not_lt_minMove _ h hμ
  have hm := minMove_mem _ h
  rcases mlt_total (minMove _ h) μ with h3 | h3 | h3
  · exfalso
    rw [List.mem_toFinset, List.mem_cons] at hm
    rcases hm with hm | hm
    · rw [hm] at h3; exact mlt_irrefl _ h3
    · exact mlt_irrefl _ (mlt_trans (List.rel_of_pairwise_cons hl hm) h3)
  · exact h3
  · exact absurd h3 h1

theorem not_mem_of_pairwise {μ : Move I} {rest : List (Move I)} (hl : (μ :: rest).Pairwise mlt) :
    μ ∉ rest := fun h => mlt_irrefl _ (List.rel_of_pairwise_cons hl h)

variable {leafC : Oracle → ℕ → Asg → Prop}

/-- **Simulation.** From a good state, the game on codes has the value of `avoidWin` on the
moves still to play, at the path given by the coded piece. -/
theorem codedGame_win_iff (T : Tables I) (U : Finset (Move I)) (hU : Closed T.offer U) (ℓ : ℕ)
    (term : Path I → Prop) (x₀ : Path I) {O : Oracle} (hO : O 0 = rowCode ι T)
    (hleaf : ∀ a, (∀ μ ∈ U, Assigned ι a μ) → Functional a →
      (leafC O ℓ a ↔ ¬ term (overlay ι x₀ a)))
    (b : GState) (hb : GoodSt ι U ℓ b) :
    (codedGame leafC O).win b ↔
      avoidWin T.offer ℓ Qk term (U.filter fun μ => mcode ι μ ∈ b.2.1) (overlay ι x₀ b.2.2) := by
  rw [avoidWin_iff_win]
  refine (avoidGame T.offer ℓ Qk term).win_map_on (codedGame leafC O)
    (fun b => (U.filter fun μ => mcode ι μ ∈ b.2.1, overlay ι x₀ b.2.2)) (GoodSt ι U ℓ)
    ?_ ?_ ?_ ?_ ?_ ?_ b hb
  · -- good states are closed under moves
    rintro ⟨ℓ', l', a⟩ s ⟨rfl, l, rfl, hl, hlU, hcov, hna, hf⟩ hd -
    cases l with
    | nil => exact absurd rfl hd
    | cons μ rest =>
      refine ⟨rfl, rest, rfl, hl.of_cons, fun ν hν => hlU ν (List.mem_cons_of_mem _ hν), ?_, ?_, ?_⟩
      · intro ν hν hνr
        by_cases he : ν = μ
        · exact ⟨s, by subst he; exact List.mem_cons_self⟩
        · obtain ⟨s', hs'⟩ := hcov ν hν (by simp [he, hνr])
          exact ⟨s', List.mem_cons_of_mem _ hs'⟩
      · rintro ν hν ⟨s', hs'⟩
        rcases List.mem_cons.mp hs' with he | he
        · obtain ⟨h1, -⟩ := Prod.ext_iff.mp he
          rw [mcode_injective ι h1] at hν
          exact not_mem_of_pairwise hl hν
        · exact hna ν (List.mem_cons_of_mem _ hν) ⟨s', he⟩
      · intro p hp q hq he
        rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
        · rfl
        · exact absurd ⟨q.2, by rw [show (mcode ι μ, q.2) = q from Prod.ext he rfl]; exact hq⟩
            (hna μ List.mem_cons_self)
        · exact absurd ⟨p.2, by rw [show (mcode ι μ, p.2) = p from Prod.ext he.symm rfl]; exact hp⟩
            (hna μ List.mem_cons_self)
        · exact hf p hp q hq he
  · -- final states
    rintro ⟨ℓ', l', a⟩ ⟨rfl, l, rfl, hl, hlU, -⟩
    show l.map (mcode ι) = [] ↔ ¬ (U.filter fun μ => mcode ι μ ∈ l.map (mcode ι)).Nonempty
    rw [filter_map_mcode ι hlU, Finset.not_nonempty_iff_eq_empty, List.toFinset_eq_empty_iff,
      List.map_eq_nil_iff]
  · -- terminal values
    rintro ⟨ℓ', l', a⟩ ⟨rfl, l, rfl, hl, hlU, hcov, hna, hf⟩ hd
    have hl0 : l = [] := List.map_eq_nil_iff.mp hd
    subst hl0
    exact hleaf a (fun μ hμ => hcov μ hμ (List.not_mem_nil)) hf
  · -- options
    rintro ⟨ℓ', l', a⟩ ⟨rfl, l, rfl, hl, hlU, hcov, hna, hf⟩ hd
    cases l with
    | nil => exact absurd rfl hd
    | cons μ rest =>
      have hV : (U.filter fun ν => mcode ι ν ∈ (μ :: rest).map (mcode ι)).Nonempty := by
        rw [filter_map_mcode ι hlU]; simp
      show gOpts O (ℓ', (μ :: rest).map (mcode ι), a) = (avoidGame T.offer ℓ' Qk term).opts _
      simp only [avoidGame, dif_pos hV]
      have hmin : minMove _ hV = μ := by
        have := minMove_cons hl (by rw [← filter_map_mcode ι hlU]; exact hV)
        convert this using 2 <;> rw [filter_map_mcode ι hlU]
      rw [hmin]
      simp only [gOpts, List.map_cons, hO]
      classical
      rw [olook_rowCode ι T (cons_overlay ι hf) (D := U.filter fun ρ => mlt ρ μ)]
      · rw [gcode, fdec_fcode]
      · intro x x' hxx'
        exact hU μ (hlU μ List.mem_cons_self) x x' fun ρ hρ hlt =>
          hxx' ρ (Finset.mem_filter.mpr ⟨hρ, hlt⟩)
      · intro ρ hρ
        obtain ⟨hρU, hlt⟩ := Finset.mem_filter.mp hρ
        refine hcov ρ hρU fun hρl => ?_
        rcases List.mem_cons.mp hρl with rfl | hρl
        · exact mlt_irrefl _ hlt
        · exact mlt_irrefl _ (mlt_trans hlt (List.rel_of_pairwise_cons hl hρl))
  · -- moves
    rintro ⟨ℓ', l', a⟩ s ⟨rfl, l, rfl, hl, hlU, hcov, hna, hf⟩ hd -
    cases l with
    | nil => exact absurd rfl hd
    | cons μ rest =>
      have hV : (U.filter fun ν => mcode ι ν ∈ (μ :: rest).map (mcode ι)).Nonempty := by
        rw [filter_map_mcode ι hlU]; simp
      have hmin : minMove _ hV = μ := by
        have := minMove_cons hl (by rw [← filter_map_mcode ι hlU]; exact hV)
        convert this using 2 <;> rw [filter_map_mcode ι hlU]
      have hext : (codedGame leafC O).ext (ℓ', (μ :: rest).map (mcode ι), a) s =
          (ℓ', rest.map (mcode ι), (mcode ι μ, s) :: a) := rfl
      rw [hext]
      simp only [avoidGame, dif_pos hV, hmin, overlay_cons]
      congr 1
      rw [filter_map_mcode ι hlU, filter_map_mcode ι (fun ν hν => hlU ν (List.mem_cons_of_mem _ hν)),
        List.toFinset_cons, Finset.erase_insert (by simpa using not_mem_of_pairwise hl)]
  · -- steps
    rintro ⟨ℓ', l', a⟩ φ ⟨rfl, l, rfl, hl, hlU, hcov, hna, hf⟩ hd
    cases l with
    | nil => exact absurd rfl hd
    | cons μ rest =>
      have hV : (U.filter fun ν => mcode ι ν ∈ (μ :: rest).map (mcode ι)).Nonempty := by
        rw [filter_map_mcode ι hlU]; simp
      have hmin : minMove _ hV = μ := by
        have := minMove_cons hl (by rw [← filter_map_mcode ι hlU]; exact hV)
        convert this using 2 <;> rw [filter_map_mcode ι hlU]
      show gStep O (ℓ', (μ :: rest).map (mcode ι), a) φ ↔ (avoidGame T.offer ℓ' Qk term).step _ φ
      simp only [avoidGame, dif_pos hV, hmin]
      simp only [gStep, List.map_cons, hO, mcode_level]
      classical
      rw [olook_rowCode ι T (cons_overlay ι hf) (D := U.filter fun ρ => mlt ρ μ), gdec_gcode]
      · intro x x' hxx'
        exact hU μ (hlU μ List.mem_cons_self) x x' fun ρ hρ hlt =>
          hxx' ρ (Finset.mem_filter.mpr ⟨hρ, hlt⟩)
      · intro ρ hρ
        obtain ⟨hρU, hlt⟩ := Finset.mem_filter.mp hρ
        refine hcov ρ hρU fun hρl => ?_
        rcases List.mem_cons.mp hρl with rfl | hρl
        · exact mlt_irrefl _ hlt
        · exact mlt_irrefl _ (mlt_trans hlt (List.rel_of_pairwise_cons hl hρl))

end Simulation

end E1154.CTM
