import D5ActualFibreTensorPolynomialSurj
import Mathlib.Algebra.Category.Ring.Constructions

/-! A field fibre of any actual original marked chart, expressed
directly over its genuine precompletion affine contraction target. -/
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartFieldFibre
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalArcChartCompletedRings
universe u
variable {K E F : Type u} [Field K] [CharZero K] [CommRing E] [Field F]
variable (c : K) (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (i : K) (hi : i ^ 2 = -1) (ρ : Local.BaseRing c →+* F)

abbrev originalChartFieldFibreRing : Type u :=
  letI : Algebra (Surface c) F := (ρ.comp (morphism c)).toAlgebra
  letI : Algebra (Surface c) (firstArcTensor c q) := chartAffineContractionAlgebra c q i hi
  F ⊗[Surface c] firstArcTensor c q

instance originalChartFieldFibreCommRing : CommRing (originalChartFieldFibreRing c q i hi ρ) := by
  letI : Algebra (Surface c) F := (ρ.comp (morphism c)).toAlgebra
  letI : Algebra (Surface c) (firstArcTensor c q) := chartAffineContractionAlgebra c q i hi
  exact inferInstanceAs (CommRing (F ⊗[Surface c] firstArcTensor c q))

def originalChartFieldFibre_scalar : F →+* originalChartFieldFibreRing c q i hi ρ := by
  letI : Algebra (Surface c) F := (ρ.comp (morphism c)).toAlgebra
  letI : Algebra (Surface c) (firstArcTensor c q) := chartAffineContractionAlgebra c q i hi
  exact (actualFibreTensorLeft (S := Surface c) (F := F) (A := firstArcTensor c q)).toRingHom

def originalChartFieldFibre_arc : firstArcTensor c q →+* originalChartFieldFibreRing c q i hi ρ := by
  letI : Algebra (Surface c) F := (ρ.comp (morphism c)).toAlgebra
  letI : Algebra (Surface c) (firstArcTensor c q) := chartAffineContractionAlgebra c q i hi
  exact (actualFibreTensorRight (S := Surface c) (F := F) (A := firstArcTensor c q)).toRingHom

theorem originalChartFieldFibre_isPushout :
    IsPushout (CommRingCat.ofHom (ρ.comp (morphism c))) (CommRingCat.ofHom (affineTargetToFirstArc c q i hi))
      (CommRingCat.ofHom (originalChartFieldFibre_scalar c q i hi ρ))
      (CommRingCat.ofHom (originalChartFieldFibre_arc c q i hi ρ)) := by
  letI : Algebra (Surface c) F := (ρ.comp (morphism c)).toAlgebra
  letI : Algebra (Surface c) (firstArcTensor c q) := chartAffineContractionAlgebra c q i hi
  exact IsPushout.of_isColimit (CommRingCat.pushoutCoconeIsColimit (Surface c) F (firstArcTensor c q))

#print axioms originalChartFieldFibre_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartFieldFibre
end
