import D5ActualBundleTransportIsoUnit
import D5ActualBaseChangeAlongRingIso
import D5ActualSchemeIsoAppRingEquiv

/-! The canonical unit of the given bundle transport along a
scheme isomorphism is base change on every actual open. This is
the same unit as the natural restriction to the double inverse
open, not a fresh comparison for each chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualBundleTransportIsoUnit_isActualBaseChange
    (ε : X ≅ Y) (T : Y.Modules) (W : Y.Opens) :
    (nativeActualBundleTransportIsoUnit ε T).IsActualAffineBaseChange W := by
  let g := ε.hom
  let T' := (nativeActualBundleTransportAlongIso ε).obj T
  let R : CommRingCat.{u} := Y.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) T') :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T') (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) T') :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let η := nativeActualBundleTransportIsoUnit ε T
  change IsBaseChange D (η.sectionAt W)
  apply actualBaseChange_of_bijective_ring_map_and_sections
  · exact (nativeActualIsoAppRingEquiv ε.symm W).bijective
  let W' := ε.inv ⁻¹ᵁ (g ⁻¹ᵁ W)
  let k : op W ⟶ op W' := (homOfLE (le_of_eq (nativeActualIso_doublePreimage ε W))).op
  let e : op W ≅ op W' := eqToIso (congrArg op (nativeActualIso_doublePreimage ε W).symm)
  have he : k = e.hom := Subsingleton.elim _ _
  change Function.Bijective (T.val.presheaf.map k)
  rw [he]
  exact ConcreteCategory.bijective_of_isIso (C := AddCommGrpCat) (T.val.presheaf.map e.hom)

#print axioms nativeActualBundleTransportIsoUnit_isActualBaseChange
end HigherReconstruction.D5ActualAffine
end
