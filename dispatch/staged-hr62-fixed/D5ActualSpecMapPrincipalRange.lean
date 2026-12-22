import HROriginalKMPrincipalRingScheme

/-! Coordinate-only description of the range of a specified Spec
map whose exact ring map is a one-generator localization. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingScheme
universe u
variable {R S : CommRingCat.{u}}

set_option maxHeartbeats 250000 in
theorem nativeActualSpecMap_principalRange
    (f : R ⟶ S) (d : R) (e : Localization.Away d ≃+* S)
    (read : e.toRingHom.comp (algebraMap R (Localization.Away d)) = f.hom) :
    Set.range (Spec.map f).base = (PrimeSpectrum.basicOpen d).carrier := by
  exact exactSpec_principalRange f.hom d e read

#print axioms nativeActualSpecMap_principalRange
end HigherReconstruction.D5ActualAffine
end
