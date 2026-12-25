import Mathlib
import TopologyByExample.Forcing.FilterMiller.Calculus
import E1154.CTM.RealsCut
import E1154.CTM.DimensionCode

/-!
# Reals, sets of reals, subrings and codes inside a transitive model (WP1, S10–S11)

Models are the transitive classes `N : Set ZFSet.{u}` of DRMacIver/topology-by-example
(`TransitiveModel`, `CTM`), at commit `bc1c08a`. Its reals are subsets of `ω`
(`FilterMiller.Real N T := FilterMiller.st T ∈ N`).

* `realCode x` is the cut code of `x : ℝ` (`ForcingToolkit.CTM.cut`) as a subset of `ω`.
  Every real has exactly one code (`realCode_injective`); `decode` inverts it.
* `RealsIn N` is the set of reals of `N`, and `SetIn N S` says that the set of codes of
  `S : Set ℝ` belongs to `N` (so `S` is a set of reals *of* `N`, as an element of `N`).
  `Set2In` is the same for subsets of the plane, through ordered pairs of codes.
* `IsSubringOfRealsIn N R` and `IsSubfieldOfRealsIn N R` (for `R : ZFSet`) state that
  `R ∈ N` is a set of real codes whose decoded image is a subring (subfield) of Mathlib's `ℝ`.
  Since `+`, `-`, `·` are first-order in the cuts (`ForcingToolkit.CTM.cut_add`, `cut_mul`),
  this is the internal notion of `N`.
* `LineCodeIn N c` and `PlaneCodeIn N c`: the dyadic code `c` (as in `E1154.Codes`) belongs to
  `N`, through its graph, a set of tuples of naturals.
* `codeDimIn N S := codeDim (LineCodeIn N) S` and `codeDim2In N Y := codeDim2 (PlaneCodeIn N) Y`:
  the Hausdorff dimension computed inside `N` through the codes of `N`.

Faithfulness in the ambient universe (`N = Set.univ`): every set of reals is in it
(`setIn_univ`), and `codeDimIn Set.univ = dimH` (`codeDimIn_univ`, `codeDim2In_univ`).

**Search record (25 Dec 2026).** topology-by-example@`bc1c08a`: reals as `Set ℕ` in
`FilterMiller.Reals`, `PartitionTight.Uniform` (`reals`, `arithClosed_reals`), `CohenSymmetry`
(`Coding.reals`); none carries a map to `ℝ`, a ring structure or a dimension. Mathlib: no
transitive models. `gh search code --language lean`: "IsSubringOfReals", "subring reals model",
"realCode ZFSet", "codeDim" give nothing.
-/

open Set MeasureTheory
open scoped ENNReal

universe u

namespace E1154.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller ForcingToolkit.CTM E1154

noncomputable section

/-! ## Codes of reals -/

/-- The code of a real: its cut, as a subset of `ω`. -/
def realCode (x : ℝ) : ZFSet.{u} := st (cut x)

/-- The real coded by a set (a junk value outside codes). -/
def decode (z : ZFSet.{u}) : ℝ := cutVal (rd (ℕ × ℕ × ℕ) z)

@[simp] theorem decode_realCode (x : ℝ) : decode (realCode.{u} x) = x := by
  simp only [decode, realCode, rd_st, cutVal_cut]

theorem realCode_injective : Function.Injective (realCode.{u}) := fun x y h => by
  rw [← decode_realCode.{u} x, h, decode_realCode]

theorem realCode_inj {x y : ℝ} : realCode.{u} x = realCode y ↔ x = y :=
  realCode_injective.eq_iff

theorem realCode_subset_omega (x : ℝ) : realCode.{u} x ⊆ ZFSet.omega := st_subset _

theorem realCode_mem_powerset (x : ℝ) : realCode.{u} x ∈ ZFSet.powerset ZFSet.omega :=
  ZFSet.mem_powerset.mpr (realCode_subset_omega x)

/-- A set is a real code. -/
def IsRealCode (z : ZFSet.{u}) : Prop := ∃ x : ℝ, z = realCode x

/-- The reals of `N`. -/
def RealsIn (N : Set ZFSet.{u}) : Set ℝ := {x | realCode.{u} x ∈ N}

theorem mem_realsIn {N : Set ZFSet.{u}} {x : ℝ} : x ∈ RealsIn N ↔ Real N (cut x) := Iff.rfl

@[simp] theorem realsIn_univ : RealsIn (Set.univ : Set ZFSet.{u}) = Set.univ :=
  Set.eq_univ_of_forall fun _ => Set.mem_univ _

/-! ## Sets of reals -/

/-- The set of codes of a set of reals. -/
def codeSet (S : Set ℝ) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ x ∈ S, z = realCode x) (ZFSet.powerset ZFSet.omega)

theorem mem_codeSet {S : Set ℝ} {z : ZFSet.{u}} : z ∈ codeSet S ↔ ∃ x ∈ S, z = realCode x := by
  unfold codeSet
  rw [ZFSet.mem_sep]
  constructor
  · exact fun h => h.2
  · rintro ⟨x, hx, rfl⟩
    exact ⟨realCode_mem_powerset x, x, hx, rfl⟩

@[simp] theorem realCode_mem_codeSet {S : Set ℝ} {x : ℝ} :
    realCode.{u} x ∈ codeSet.{u} S ↔ x ∈ S := by
  rw [mem_codeSet]
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [realCode_injective h]
  · exact fun hx => ⟨x, hx, rfl⟩

theorem codeSet_injective : Function.Injective (codeSet.{u}) := fun S T h => by
  ext x
  rw [← realCode_mem_codeSet.{u} (S := S), h, realCode_mem_codeSet]

/-- `S` is a set of reals belonging to `N` (through the set of its codes). -/
def SetIn (N : Set ZFSet.{u}) (S : Set ℝ) : Prop := codeSet.{u} S ∈ N

@[simp] theorem setIn_univ (S : Set ℝ) : SetIn (Set.univ : Set ZFSet.{u}) S := Set.mem_univ _

/-- The elements of a set of reals of `N` are reals of `N`. -/
theorem SetIn.subset_realsIn {N : Set ZFSet.{u}} [TransitiveModel N] {S : Set ℝ}
    (h : SetIn N S) : S ⊆ RealsIn N := fun _ hx =>
  TransitiveModel.trans h (realCode_mem_codeSet.mpr hx)

/-- The reals coded by the elements of a set. -/
def realsOf (R : ZFSet.{u}) : Set ℝ := {x | realCode.{u} x ∈ R}

@[simp] theorem realsOf_codeSet (S : Set ℝ) : realsOf (codeSet.{u} S) = S := by
  ext x
  exact realCode_mem_codeSet

theorem codeSet_realsOf {R : ZFSet.{u}} (hR : ∀ z ∈ R, IsRealCode z) :
    codeSet (realsOf R) = R := by
  ext z
  rw [mem_codeSet]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    obtain ⟨x, rfl⟩ := hR z hz
    exact ⟨x, hz, rfl⟩

/-! ## Subrings and subfields of the reals of a model -/

/-- `R ∈ N` is a set of real codes whose decoded image is a subring of `ℝ`. -/
def IsSubringOfRealsIn (N : Set ZFSet.{u}) (R : ZFSet.{u}) : Prop :=
  R ∈ N ∧ (∀ z ∈ R, IsRealCode z) ∧ ∃ S : Subring ℝ, (S : Set ℝ) = realsOf R

/-- `R ∈ N` is a set of real codes whose decoded image is a subfield of `ℝ`. -/
def IsSubfieldOfRealsIn (N : Set ZFSet.{u}) (R : ZFSet.{u}) : Prop :=
  R ∈ N ∧ (∀ z ∈ R, IsRealCode z) ∧ ∃ F : Subfield ℝ, (F : Set ℝ) = realsOf R

theorem isSubringOfRealsIn_iff {N : Set ZFSet.{u}} {R : ZFSet.{u}} :
    IsSubringOfRealsIn N R ↔ ∃ S : Subring ℝ, R = codeSet (S : Set ℝ) ∧ SetIn N (S : Set ℝ) := by
  constructor
  · rintro ⟨hRN, hR, S, hS⟩
    have h : R = codeSet (S : Set ℝ) := by rw [hS, codeSet_realsOf hR]
    exact ⟨S, h, by rw [SetIn, ← h]; exact hRN⟩
  · rintro ⟨S, rfl, hS⟩
    refine ⟨hS, fun z hz => ?_, S, (realsOf_codeSet _).symm⟩
    obtain ⟨x, -, rfl⟩ := mem_codeSet.mp hz
    exact ⟨x, rfl⟩

theorem isSubfieldOfRealsIn_iff {N : Set ZFSet.{u}} {R : ZFSet.{u}} :
    IsSubfieldOfRealsIn N R ↔
      ∃ F : Subfield ℝ, R = codeSet (F : Set ℝ) ∧ SetIn N (F : Set ℝ) := by
  constructor
  · rintro ⟨hRN, hR, F, hF⟩
    have h : R = codeSet (F : Set ℝ) := by rw [hF, codeSet_realsOf hR]
    exact ⟨F, h, by rw [SetIn, ← h]; exact hRN⟩
  · rintro ⟨F, rfl, hF⟩
    refine ⟨hF, fun z hz => ?_, F, (realsOf_codeSet _).symm⟩
    obtain ⟨x, -, rfl⟩ := mem_codeSet.mp hz
    exact ⟨x, rfl⟩

/-! ## Points and sets of the plane -/

/-- The code of a point of the plane: the ordered pair of the codes of its coordinates. -/
def planeCode (p : ℝ × ℝ) : ZFSet.{u} := ZFSet.pair (realCode p.1) (realCode p.2)

theorem planeCode_injective : Function.Injective (planeCode.{u}) := fun p q h => by
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp h
  exact Prod.ext (realCode_injective h1) (realCode_injective h2)

/-- The set of codes of a set of points of the plane. -/
def codeSet2 (Y : Set (ℝ × ℝ)) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ p ∈ Y, z = planeCode p)
    (ZFSet.prod (ZFSet.powerset ZFSet.omega) (ZFSet.powerset ZFSet.omega))

theorem mem_codeSet2 {Y : Set (ℝ × ℝ)} {z : ZFSet.{u}} :
    z ∈ codeSet2 Y ↔ ∃ p ∈ Y, z = planeCode p := by
  unfold codeSet2
  rw [ZFSet.mem_sep]
  constructor
  · exact fun h => h.2
  · rintro ⟨p, hp, rfl⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨realCode_mem_powerset _, realCode_mem_powerset _⟩, p, hp, rfl⟩

@[simp] theorem planeCode_mem_codeSet2 {Y : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    planeCode.{u} p ∈ codeSet2.{u} Y ↔ p ∈ Y := by
  rw [mem_codeSet2]
  constructor
  · rintro ⟨q, hq, h⟩
    rwa [planeCode_injective h]
  · exact fun hp => ⟨p, hp, rfl⟩

/-- `Y` is a set of points of the plane belonging to `N`. -/
def Set2In (N : Set ZFSet.{u}) (Y : Set (ℝ × ℝ)) : Prop := codeSet2.{u} Y ∈ N

@[simp] theorem set2In_univ (Y : Set (ℝ × ℝ)) : Set2In (Set.univ : Set ZFSet.{u}) Y :=
  Set.mem_univ _

/-- A set of the plane of `N` has its points in `N`. -/
theorem Set2In.fst_mem {N : Set ZFSet.{u}} [TransitiveModel N] {Y : Set (ℝ × ℝ)}
    (hY : Set2In N Y) {p : ℝ × ℝ} (hp : p ∈ Y) : p.1 ∈ RealsIn N ∧ p.2 ∈ RealsIn N := by
  have h1 : planeCode.{u} p ∈ N := TransitiveModel.trans hY (planeCode_mem_codeSet2.mpr hp)
  have ha : ({realCode.{u} p.1} : ZFSet.{u}) ∈ N :=
    TransitiveModel.trans h1 (by simp [planeCode, ZFSet.pair])
  have hab : ({realCode.{u} p.1, realCode.{u} p.2} : ZFSet.{u}) ∈ N :=
    TransitiveModel.trans h1 (by simp [planeCode, ZFSet.pair])
  exact ⟨TransitiveModel.trans ha (ZFSet.mem_singleton.mpr rfl),
    TransitiveModel.trans hab (by simp)⟩

/-! ## Dyadic codes inside a model -/

/-- The graph of a line code: the triples `(n, a, b)` with `a - b ∈ c n`. -/
def lineGraph (c : LineCode) : Set (ℕ × ℕ × ℕ) := {t | ((t.2.1 : ℤ) - t.2.2) ∈ c t.1}

theorem lineGraph_injective : Function.Injective lineGraph := fun c c' h => by
  funext n
  ext j
  have key : ∀ d : LineCode, j ∈ d n ↔ (n, j.toNat, (-j).toNat) ∈ lineGraph d := by
    intro d
    change j ∈ d n ↔ ((j.toNat : ℤ) - ((-j).toNat : ℤ)) ∈ d n
    rw [Int.toNat_sub_toNat_neg]
  rw [key c, key c', h]

/-- The graph of a plane code. -/
def planeGraph (c : PlaneCode) : Set (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) :=
  {t | (((t.2.1.1 : ℤ) - t.2.1.2), ((t.2.2.1 : ℤ) - t.2.2.2)) ∈ c t.1}

theorem planeGraph_injective : Function.Injective planeGraph := fun c c' h => by
  funext n
  ext j
  have key : ∀ d : PlaneCode,
      j ∈ d n ↔ (n, (j.1.toNat, (-j.1).toNat), (j.2.toNat, (-j.2).toNat)) ∈ planeGraph d := by
    intro d
    change j ∈ d n ↔ (((j.1.toNat : ℤ) - ((-j.1).toNat : ℤ)),
      ((j.2.toNat : ℤ) - ((-j.2).toNat : ℤ))) ∈ d n
    rw [Int.toNat_sub_toNat_neg, Int.toNat_sub_toNat_neg]
  rw [key c, key c', h]

theorem mem_fullCode_iff (n0 n a b : ℕ) :
    ((a : ℤ) - b) ∈ fullCode n0 n ↔ n0 ≤ n ∧ b ≤ a + n * 2 ^ n ∧ a ≤ b + n * 2 ^ n := by
  unfold fullCode
  split_ifs with h
  · simp only [Finset.mem_Icc, h, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have : (b : ℤ) ≤ a + n * 2 ^ n := by linarith
        exact_mod_cast this
      · have : (a : ℤ) ≤ b + n * 2 ^ n := by linarith
        exact_mod_cast this
    · rintro ⟨h1, h2⟩
      have h1' : (b : ℤ) ≤ a + n * 2 ^ n := by exact_mod_cast h1
      have h2' : (a : ℤ) ≤ b + n * 2 ^ n := by exact_mod_cast h2
      constructor <;> linarith
  · simp [h]

/-- The graph of a full code is arithmetic. -/
theorem lineGraph_fullCode (n0 : ℕ) : lineGraph (fullCode n0) =
    {t | n0 ≤ t.1 ∧ t.2.2 ≤ t.2.1 + t.1 * 2 ^ t.1 ∧ t.2.1 ≤ t.2.2 + t.1 * 2 ^ t.1} := by
  ext t
  exact mem_fullCode_iff n0 t.1 t.2.1 t.2.2

theorem planeGraph_fullCode2 (n0 : ℕ) : planeGraph (fullCode2 n0) =
    {t | (n0 ≤ t.1 ∧ t.2.1.2 ≤ t.2.1.1 + t.1 * 2 ^ t.1 ∧ t.2.1.1 ≤ t.2.1.2 + t.1 * 2 ^ t.1) ∧
      (n0 ≤ t.1 ∧ t.2.2.2 ≤ t.2.2.1 + t.1 * 2 ^ t.1 ∧ t.2.2.1 ≤ t.2.2.2 + t.1 * 2 ^ t.1)} := by
  ext t
  change (_, _) ∈ fullCode n0 t.1 ×ˢ fullCode n0 t.1 ↔ _
  rw [Finset.mem_product]
  exact and_congr (mem_fullCode_iff n0 t.1 t.2.1.1 t.2.1.2) (mem_fullCode_iff n0 t.1 t.2.2.1 t.2.2.2)

/-- The graph of the projection of a plane code, through the graph of the plane code. -/
theorem lineGraph_projCode (e : PlaneCode) : lineGraph (projCode e) =
    {t | ∃ p q : ℕ, (t.1, (t.2.1, t.2.2), (p, q)) ∈ planeGraph e} := by
  ext ⟨n, a, b⟩
  change ((a : ℤ) - b) ∈ (e n).image Prod.fst ↔ ∃ p q : ℕ, (((a : ℤ) - b), ((p : ℤ) - q)) ∈ e n
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨j, k⟩, hjk, rfl⟩
    refine ⟨k.toNat, (-k).toNat, ?_⟩
    rw [Int.toNat_sub_toNat_neg]
    exact hjk
  · rintro ⟨p, q, h⟩
    exact ⟨_, h, rfl⟩

theorem planeGraph_glue (e : ℕ → PlaneCode) (m0 : ℕ) : planeGraph (glue e m0) =
    {t | m0 ≤ t.1 ∧ ∃ n ≤ t.1, t ∈ planeGraph (e n)} := by
  ext t
  exact mem_glue

theorem lineGraph_unionCode (c c' : LineCode) (m0 : ℕ) : lineGraph (unionCode c c' m0) =
    {t | m0 ≤ t.1 ∧ (t ∈ lineGraph c ∨ t ∈ lineGraph c')} := by
  ext t
  exact mem_unionCode

/-- The line code `c` belongs to `N`. -/
def LineCodeIn (N : Set ZFSet.{u}) (c : LineCode) : Prop := Real N (lineGraph c)

/-- The plane code `c` belongs to `N`. -/
def PlaneCodeIn (N : Set ZFSet.{u}) (c : PlaneCode) : Prop := Real N (planeGraph c)

@[simp] theorem lineCodeIn_univ (c : LineCode) : LineCodeIn (Set.univ : Set ZFSet.{u}) c :=
  Set.mem_univ _

@[simp] theorem planeCodeIn_univ (c : PlaneCode) : PlaneCodeIn (Set.univ : Set ZFSet.{u}) c :=
  Set.mem_univ _

/-! ## Slaloms inside a model -/

/-- The graph of a slalom `S : ℕ → Finset ℕ`: the pairs `(k, w)` with `w ∈ S k`. -/
def slalomGraph (S : ℕ → Finset ℕ) : Set (ℕ × ℕ) := {p | p.2 ∈ S p.1}

theorem slalomGraph_injective : Function.Injective slalomGraph := fun S S' h => by
  funext k
  ext w
  have key : ∀ T : ℕ → Finset ℕ, w ∈ T k ↔ (k, w) ∈ slalomGraph T := fun _ => Iff.rfl
  rw [key S, key S', h]

/-- The slalom `S` belongs to `N`. -/
def SlalomIn (N : Set ZFSet.{u}) (S : ℕ → Finset ℕ) : Prop := Real N (slalomGraph S)

/-! ## Dimension inside a model -/

/-- Hausdorff dimension of a set of reals computed in `N`: through the codes of `N`. -/
def codeDimIn (N : Set ZFSet.{u}) (S : Set ℝ) : ℝ≥0∞ := codeDim (LineCodeIn N) S

/-- Hausdorff dimension of a set of points of the plane computed in `N`. -/
def codeDim2In (N : Set ZFSet.{u}) (Y : Set (ℝ × ℝ)) : ℝ≥0∞ := codeDim2 (PlaneCodeIn N) Y

/-- **Faithfulness**: in the ambient universe, `codeDimIn` is `dimH`. -/
theorem codeDimIn_univ (S : Set ℝ) : codeDimIn (Set.univ : Set ZFSet.{u}) S = dimH S := by
  have h : LineCodeIn (Set.univ : Set ZFSet.{u}) = fun _ => True :=
    funext fun c => propext ⟨fun _ => trivial, fun _ => lineCodeIn_univ c⟩
  rw [codeDimIn, h, codeDim_univ]

/-- **Faithfulness** in the plane. -/
theorem codeDim2In_univ (Y : Set (ℝ × ℝ)) :
    codeDim2In (Set.univ : Set ZFSet.{u}) Y = dimH Y := by
  have h : PlaneCodeIn (Set.univ : Set ZFSet.{u}) = fun _ => True :=
    funext fun c => propext ⟨fun _ => trivial, fun _ => planeCodeIn_univ c⟩
  rw [codeDim2In, h, codeDim2_univ]

/-- The internal dimension bounds the true one from above. -/
theorem dimH_le_codeDimIn (N : Set ZFSet.{u}) (S : Set ℝ) : dimH S ≤ codeDimIn N S :=
  dimH_le_codeDim

theorem dimH_le_codeDim2In (N : Set ZFSet.{u}) (Y : Set (ℝ × ℝ)) : dimH Y ≤ codeDim2In N Y :=
  dimH_le_codeDim2

theorem codeDimIn_mono {N : Set ZFSet.{u}} {S T : Set ℝ} (h : S ⊆ T) :
    codeDimIn N S ≤ codeDimIn N T := codeDim_mono h

theorem codeDim2In_mono {N : Set ZFSet.{u}} {Y Z : Set (ℝ × ℝ)} (h : Y ⊆ Z) :
    codeDim2In N Y ≤ codeDim2In N Z := codeDim2_mono h

/-- A larger model has more codes, hence a smaller (or equal) internal dimension. -/
theorem codeDimIn_anti {N N' : Set ZFSet.{u}} (h : N ⊆ N') (S : Set ℝ) :
    codeDimIn N' S ≤ codeDimIn N S := codeDim_anti fun _ hc => h hc

theorem codeDim2In_anti {N N' : Set ZFSet.{u}} (h : N ⊆ N') (Y : Set (ℝ × ℝ)) :
    codeDim2In N' Y ≤ codeDim2In N Y := codeDim2_anti fun _ hc => h hc

end

end E1154.CTM
