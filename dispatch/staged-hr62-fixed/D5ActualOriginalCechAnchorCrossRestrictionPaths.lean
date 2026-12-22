import D5ActualOriginalCechAnchorFaceSectionEquiv
import HigherReconstruction.D5ActualCechAnchorCrossSign

/-! The two unsigned off-anchor paths on sections of the same
original T. Their section reads are restrictions along two equal
morphisms of actual opens. No cochain, sign cancellation, or
comparison with global cohomology is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

theorem nativeD5OriginalCechAnchor_crossRestrictionPaths
    (s : Finset (Fin 6)) (b : Face s) (ha : a ∉ s)
    (x : chartSections (nativeD5OriginalCechWindow K V ((insert a s).erase b.val)) T) :
    let S := insert a s
    let r := s.erase b.val
    let e := congrArg (nativeD5OriginalCechWindow K V)
      (nativeActualCechAnchor_erase_other s a b.val ha b.property)
    let y : chartSections (nativeD5OriginalCechWindow K V (insert a r)) T :=
      T.val.presheaf.map (eqToHom e.symm).op x
    (nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h s).symm
        ((nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val S)).val.app (op V) x) =
      (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val s)).val.app (op V)
        ((nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h r).symm y) := by
  let S := insert a s
  let r := s.erase b.val
  let A := nativeD5OriginalCechWindow K V (S.erase b.val)
  let B := nativeD5OriginalCechWindow K V S
  let P := nativeD5OriginalCechWindow K V (insert a r)
  let Q := nativeD5OriginalCechWindow K V r
  let W := nativeD5OriginalCechWindow K V s
  let F := T.val.presheaf
  let e : A = P := congrArg (nativeD5OriginalCechWindow K V)
    (nativeActualCechAnchor_erase_other s a b.val ha b.property)
  let j : op A ⟶ op P := (eqToHom e.symm).op
  let f : op A ⟶ op B := (nativeD5OriginalCechWindow_restriction K V (Finset.erase_subset b.val S)).op
  let u : op B ⟶ op W := (eqToHom (nativeD5OriginalCechWindow_anchor_open K V a h s).symm).op
  let v : op P ⟶ op Q := (eqToHom (nativeD5OriginalCechWindow_anchor_open K V a h r).symm).op
  let g : op Q ⟶ op W := (nativeD5OriginalCechWindow_restriction K V (Finset.erase_subset b.val s)).op
  let y : chartSections P T := F.map j x
  let l : chartSections B T :=
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val S)).val.app (op V) x
  let k : chartSections Q T := (nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h r).symm y
  have arrows : f ≫ u = (j ≫ v) ≫ g := Subsingleton.elim _ _
  have maps : F.map f ≫ F.map u = (F.map j ≫ F.map v) ≫ F.map g := by
    have eq := congrArg (fun p : op A ⟶ op W => F.map p) arrows
    simpa only [F.map_comp] using eq
  calc
    _ = F.map u (F.map f x) :=
      (nativeD5OriginalCechAnchorFaceSectionEquiv_symm_apply K T V a h s l).trans
        (congrArg (fun z : chartSections B T => F.map u z)
          (nativeD5OriginalCechCoefficientFace_sections K T (Finset.erase_subset b.val S) V x))
    _ = F.map g (F.map v y) :=
      congrArg (fun p : F.obj (op A) ⟶ F.obj (op W) => p x) maps
    _ = _ := ((nativeD5OriginalCechCoefficientFace_sections K T (Finset.erase_subset b.val s) V k).trans
      (congrArg (fun z : chartSections Q T => F.map g z)
        (nativeD5OriginalCechAnchorFaceSectionEquiv_symm_apply K T V a h r y))).symm

#print axioms nativeD5OriginalCechAnchor_crossRestrictionPaths
end HigherReconstruction.D5ActualAffine
end
