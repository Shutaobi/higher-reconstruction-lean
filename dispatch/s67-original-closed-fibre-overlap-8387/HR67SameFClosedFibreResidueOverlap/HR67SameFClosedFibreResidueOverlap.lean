import D5ActualContractionGammaHomNaturality
import D5ActualSectionsEndFaceComposition
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! Ordinary residue ideals along the actual original open restriction.
For W = U ∩ V, both chart legs extend the very same closed-point
ideal on Γ(X,W). No quotient overlap, affineness, or Cartesian
comparison is imported as an extra hypothesis. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}
  (f : X ⟶ Spec R) (U W : X.Opens) (h : W ≤ U)

theorem nativeSameFClosedFibreScalar_restrictHom :
    (X.presheaf.map (homOfLE h).op).hom.comp
        (nativeActualOpenBaseScalar (nativeActualContractionGammaHom f) U) =
      nativeActualOpenBaseScalar (nativeActualContractionGammaHom f) W :=
  RingHom.ext fun r => nativeActualOpenBaseScalar_face (nativeActualContractionGammaHom f) U W h r

variable [IsLocalRing R]

theorem nativeSameFClosedFibreResidueIdeal_restrict :
    ((IsLocalRing.maximalIdeal R).map
        (nativeActualOpenBaseScalar (nativeActualContractionGammaHom f) U)).map
      (X.presheaf.map (homOfLE h).op).hom =
    (IsLocalRing.maximalIdeal R).map
      (nativeActualOpenBaseScalar (nativeActualContractionGammaHom f) W) := by
  rw [Ideal.map_map, nativeSameFClosedFibreScalar_restrictHom f U W h]

#print axioms nativeSameFClosedFibreScalar_restrictHom
#print axioms nativeSameFClosedFibreResidueIdeal_restrict
end HigherReconstruction.D5ActualAffine
end
