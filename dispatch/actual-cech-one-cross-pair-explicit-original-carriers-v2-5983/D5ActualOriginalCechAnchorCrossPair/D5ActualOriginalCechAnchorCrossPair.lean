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
  change (sign S a • (F.map q (sign S b • y) : Out)) +
      (sign s b • ((nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b s)).val.app
        (op V) (sign (insert a (s.erase b)) a • z) : Out)) = (0 : Out)
  have yread : y = F.map f x :=
    nativeD5OriginalCechCoefficientFace_sections K T (Finset.erase_subset b S) V x
  have zread :
      ((nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b s)).val.app (op V)
          (sign (insert a (s.erase b)) a • z) : Out) =
        F.map g (sign (insert a (s.erase b)) a • z) :=
    nativeD5OriginalCechCoefficientFace_sections K T (Finset.erase_subset b s) V
      (sign (insert a (s.erase b)) a • z)
  rw [yread, zread]
  simp only [z, map_zsmul, smul_smul]
  rw [same, nativeActualCechAnchor_crossSign s a b ha hb, neg_smul, neg_add_cancel]

#print axioms nativeD5OriginalCechWindow_anchor_erase_open
#print axioms nativeD5OriginalCechWindow_anchor_crossPair
end HigherReconstruction.D5ActualAffine
end
