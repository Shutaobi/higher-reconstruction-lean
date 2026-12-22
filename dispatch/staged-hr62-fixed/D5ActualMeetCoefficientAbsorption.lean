import D5ActualMeetCoefficientModuleMap
import D5ActualModuleIsoOfSectionBijective
import D5ActualMeetSectionsInsideOriginalFace
import D5ActualOriginalCechCoefficientAugmentationLeg

/-! On actual opens V ≤ W, meeting with V absorbs an earlier
meet with W. This is the literal section restriction isomorphism
and its inverse in the original module-sheaf category. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualMeetCoefficientAbsorption (W V : X.Opens) (h : V ≤ W) (T : X.Modules) :
    nativeActualMeetCoefficientSheaf V T ≅
      nativeActualMeetCoefficientSheaf V (nativeActualMeetCoefficientSheaf W T) := by
  let M := nativeActualMeetCoefficientSheaf V T
  let N := nativeActualMeetCoefficientSheaf V (nativeActualMeetCoefficientSheaf W T)
  let i : T ⟶ nativeActualMeetCoefficientSheaf W T := nativeActualMeetCoefficientAugmentationLeg W T
  let a : M ⟶ N := nativeActualMeetCoefficientModuleMap V i
  refine nativeActualModuleIsoOfSectionBijective a ?_
  intro Z
  let ZV := Z.unop ⊓ V
  let l : ZV ≤ W := (inf_le_right : ZV ≤ V).trans h
  let e := nativeActualMeetSectionsInsideEquiv W ZV l T
  have read (x : chartSections ZV T) : a.val.app Z x = e x :=
    nativeActualMeetCoefficientModuleMap_sections V i Z.unop x
  constructor
  · intro x y hxy
    exact e.injective ((read x).symm.trans (hxy.trans (read y)))
  · intro y
    obtain ⟨x, hx⟩ := e.surjective y
    exact ⟨x, (read x).trans hx⟩

theorem nativeActualMeetCoefficientAbsorption_hom_sections
    (W V : X.Opens) (h : V ≤ W) (T : X.Modules) (Z : X.Opens)
    (x : chartSections (Z ⊓ V) T) :
    (nativeActualMeetCoefficientAbsorption W V h T).hom.val.app (op Z) x =
      nativeActualMeetSectionsInsideEquiv W (Z ⊓ V) (inf_le_right.trans h) T x :=
  nativeActualMeetCoefficientModuleMap_sections V (nativeActualMeetCoefficientAugmentationLeg W T) Z x

theorem nativeActualMeetCoefficientAbsorption_inv_sections
    (W V : X.Opens) (h : V ≤ W) (T : X.Modules) (Z : X.Opens)
    (y : chartSections (Z ⊓ V) (nativeActualMeetCoefficientSheaf W T)) :
    (nativeActualMeetCoefficientAbsorption W V h T).inv.val.app (op Z) y =
      (nativeActualMeetSectionsInsideEquiv W (Z ⊓ V) (inf_le_right.trans h) T).symm y := by
  let N := nativeActualMeetCoefficientSheaf V (nativeActualMeetCoefficientSheaf W T)
  let a := nativeActualMeetCoefficientAbsorption W V h T
  let e := nativeActualMeetSectionsInsideEquiv W (Z ⊓ V) (inf_le_right.trans h) T
  let x : chartSections (Z ⊓ V) T := a.inv.val.app (op Z) y
  have hy : a.hom.val.app (op Z) x = y :=
    congrArg (fun f : N ⟶ N => f.val.app (op Z) y) a.inv_hom_id
  have hx : e x = y :=
    (nativeActualMeetCoefficientAbsorption_hom_sections W V h T Z x).symm.trans hy
  exact e.injective (hx.trans (e.apply_symm_apply y).symm)

#print axioms nativeActualMeetCoefficientAbsorption
#print axioms nativeActualMeetCoefficientAbsorption_hom_sections
#print axioms nativeActualMeetCoefficientAbsorption_inv_sections
end HigherReconstruction.D5ActualAffine
end
