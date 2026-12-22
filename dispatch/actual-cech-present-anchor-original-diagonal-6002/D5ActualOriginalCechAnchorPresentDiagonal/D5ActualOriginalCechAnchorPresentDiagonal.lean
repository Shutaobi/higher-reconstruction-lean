import D5ActualOriginalCechCoefficientFace
import D5ActualOriginalCechAnchorDiagonalSummand

/-! The complementary local branch with the anchor in the output
support. Only deleting the anchor removes it. For that face, first
transport the original T section to the erased window and then apply
the real coefficient restriction back, with the two ordered signs.
There is no global splitting or positive vanishing assertion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

theorem nativeActualCechAnchor_present_support {m : ℕ} (s : Finset (Fin m))
    (a : Fin m) (ha : a ∈ s) :
    insert a (s.erase a) = s ∧ ∀ b : Face s, (a ∈ s.erase b.val ↔ a ≠ b.val) := by
  refine ⟨?_, ?_⟩
  · ext i
    constructor
    · intro hi
      rcases Finset.mem_insert.mp hi with eq | hmem
      · exact eq.symm ▸ ha
      · exact (Finset.mem_erase.mp hmem).2
    · intro hi
      by_cases eq : i = a
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨eq, hi⟩))
  · intro b
    exact ⟨fun hmem => (Finset.mem_erase.mp hmem).1, fun hne => Finset.mem_erase.mpr ⟨hne, ha⟩⟩

variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalCechWindow_anchor_present_open
    (V : (literalSixChartScheme K).Opens) (a : Fin 6)
    (h : V ≤ nativeD5OriginalSixOrderedAtlas K a) (s : Finset (Fin 6)) (ha : a ∈ s) :
    nativeD5OriginalCechWindow K V s = nativeD5OriginalCechWindow K V (s.erase a) :=
  (congrArg (nativeD5OriginalCechWindow K V) (nativeActualCechAnchor_present_support s a ha).1).symm.trans
    (nativeD5OriginalCechWindow_anchor_open K V a h (s.erase a))

theorem nativeD5OriginalCechWindow_anchor_presentDiagonal
    (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens) (a : Fin 6)
    (h : V ≤ nativeD5OriginalSixOrderedAtlas K a) (s : Finset (Fin 6)) (ha : a ∈ s)
    (x : chartSections (nativeD5OriginalCechWindow K V s) T) :
    let e := nativeD5OriginalCechWindow_anchor_present_open K V a h s ha
    let F := T.val.presheaf
    let Out := chartSections (nativeD5OriginalCechWindow K V s) T
    let y : chartSections (nativeD5OriginalCechWindow K V (s.erase a)) T :=
      F.map (eqToHom e.symm).op x
    let z : Out := (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset a s)).val.app
      (op V) (sign s a • y)
    (sign s a • z : Out) = x := by
  let A := nativeD5OriginalCechWindow K V s
  let B := nativeD5OriginalCechWindow K V (s.erase a)
  let e : A = B := nativeD5OriginalCechWindow_anchor_present_open K V a h s ha
  let F := T.val.presheaf
  let Out := chartSections A T
  let p : op A ⟶ op B := (eqToHom e.symm).op
  let r : op B ⟶ op A := (nativeD5OriginalCechWindow_restriction K V (Finset.erase_subset a s)).op
  let y : chartSections B T := F.map p x
  let z : Out := (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset a s)).val.app
    (op V) (sign s a • y)
  have path : p ≫ r = 𝟙 (op A) := Subsingleton.elim _ _
  have comp : F.map p ≫ F.map r = 𝟙 (F.obj (op A)) := by
    rw [← F.map_comp, path, F.map_id]
  have read : F.map r y = x :=
    congrArg (fun f : F.obj (op A) ⟶ F.obj (op A) => f x) comp
  have faceRead : z = (F.map r (sign s a • y) : Out) :=
    nativeD5OriginalCechCoefficientFace_sections K T (Finset.erase_subset a s) V (sign s a • y)
  have same : (sign s a • z : Out) = x := by
    rw [faceRead, map_zsmul, smul_smul, nativeActualCechSign_mul_self, one_smul, read]
  exact same

#print axioms nativeActualCechAnchor_present_support
#print axioms nativeD5OriginalCechWindow_anchor_present_open
#print axioms nativeD5OriginalCechWindow_anchor_presentDiagonal
end HigherReconstruction.D5ActualAffine
end
