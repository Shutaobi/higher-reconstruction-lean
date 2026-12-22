import HigherReconstruction.D5ActualCechAnchorCrossSign
import D5ActualOriginalCechCoefficientFace

/-! One ordered off-anchor pair on the original Čech coefficient
sheaf. The two local restrictions of the same T are literally the
same section map from the common window, and the ordered signs from
the existing deletion involution are opposite. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalCechWindow_anchor_erase_open
    (V : (literalSixChartScheme K).Opens) (a : Fin 6)
    (h : V ≤ nativeD5OriginalSixOrderedAtlas K a) (s : Finset (Fin 6))
    (b : Fin 6) (ha : a ∉ s) (hb : b ∈ s) :
    nativeD5OriginalCechWindow K V ((insert a s).erase b) =
      nativeD5OriginalCechWindow K V (s.erase b) :=
  (congrArg (nativeD5OriginalCechWindow K V) (nativeActualCechAnchor_erase_other s a b ha hb)).trans
    (nativeD5OriginalCechWindow_anchor_open K V a h (s.erase b))

theorem nativeD5OriginalCechWindow_anchor_crossPair
    (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens) (a : Fin 6)
    (h : V ≤ nativeD5OriginalSixOrderedAtlas K a) (s : Finset (Fin 6))
    (b : Fin 6) (ha : a ∉ s) (hb : b ∈ s)
    (x : chartSections (nativeD5OriginalCechWindow K V ((insert a s).erase b)) T) :
    let S := insert a s
    let eu := nativeD5OriginalCechWindow_anchor_erase_open K V a h s b ha hb
    let es := nativeD5OriginalCechWindow_anchor_open K V a h s
    let F := T.val.presheaf
    let Out := chartSections (nativeD5OriginalCechWindow K V s) T
    let leftInput : chartSections (nativeD5OriginalCechWindow K V S) T :=
      (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b S)).val.app (op V) x
    let rightInput : chartSections (nativeD5OriginalCechWindow K V (s.erase b)) T :=
      F.map (eqToHom eu.symm).op x
    let left : Out := F.map (eqToHom es.symm).op (sign S b • leftInput)
    let right : Out := (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b s)).val.app (op V)
      (sign (insert a (s.erase b)) a • rightInput)
    (sign S a • left : Out) + (sign s b • right : Out) = (0 : Out) := by
  let S := insert a s
  let eu := nativeD5OriginalCechWindow_anchor_erase_open K V a h s b ha hb
  let es := nativeD5OriginalCechWindow_anchor_open K V a h s
  let F := T.val.presheaf
  let src := nativeD5OriginalCechWindow K V (S.erase b)
  let tgt := nativeD5OriginalCechWindow K V s
  let p := (eqToHom eu.symm).op
  let q := (eqToHom es.symm).op
  let f := (nativeD5OriginalCechWindow_restriction K V (Finset.erase_subset b S)).op
  let g := (nativeD5OriginalCechWindow_restriction K V (Finset.erase_subset b s)).op
  have paths : f ≫ q = p ≫ g := Subsingleton.elim _ _
  have maps : F.map f ≫ F.map q = F.map p ≫ F.map g := by
    rw [← F.map_comp, ← F.map_comp, paths]
  have same : F.map q (F.map f x) = F.map g (F.map p x) :=
    congrArg (fun j : F.obj (op src) ⟶ F.obj (op tgt) => j x) maps
  let Out := chartSections tgt T
  let y : chartSections (nativeD5OriginalCechWindow K V S) T :=
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b S)).val.app (op V) x
  let z : chartSections (nativeD5OriginalCechWindow K V (s.erase b)) T := F.map p x
  let L : Out := F.map q (sign S b • y)
  let w := sign (insert a (s.erase b)) a
  let R : Out := (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b s)).val.app (op V) (w • z)
  let v : Out := F.map g (F.map p x)
  have yread : y = F.map f x :=
    nativeD5OriginalCechCoefficientFace_sections K T (Finset.erase_subset b S) V x
  have Lread : L = (sign S b • v : Out) := by
    calc
      L = (F.map q (sign S b • F.map f x) : Out) :=
        congrArg (fun y' : chartSections (nativeD5OriginalCechWindow K V S) T =>
          (F.map q (sign S b • y') : Out)) yread
      _ = _ := by rw [map_zsmul, same]
  have Rread : R = (w • v : Out) := by
    calc
      R = (F.map g (w • z) : Out) :=
        nativeD5OriginalCechCoefficientFace_sections K T (Finset.erase_subset b s) V (w • z)
      _ = _ := by rw [map_zsmul]
  have norm : (sign S a • L : Out) + (sign s b • R : Out) = (0 : Out) := by
    have weights : sign S a * sign S b = -(sign s b * w) :=
      nativeActualCechAnchor_crossSign s a b ha hb
    simp only [Lread, Rread, smul_smul]
    rw [weights, neg_smul, neg_add_cancel]
  exact norm

#print axioms nativeD5OriginalCechWindow_anchor_erase_open
#print axioms nativeD5OriginalCechWindow_anchor_crossPair
end HigherReconstruction.D5ActualAffine
end
