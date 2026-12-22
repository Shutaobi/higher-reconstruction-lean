import HROriginalKMOriginalArcFirstChartRings

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings

open GenericDoubleRoot Weyl Singular HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalWireArcUniversalLift KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
universe u
variable {K : Type u} [Field K]
variable (c : K)
variable {E : Type u} [CommRing E]
variable (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)

variable (i : K) (hi : i ^ 2 = -1)
variable [CharZero K]

def chartAffineContractionAlgebra : Algebra (Surface c) (firstArcTensor c q) :=
  (affineTargetToFirstArc c q i hi).toAlgebra

def completedOriginalTargetAlgebra : Algebra (Surface c) (Local.BaseRing c) :=
  (morphism c).toAlgebra

abbrev secondCompletedArcTensor : Type u :=
  letI : Algebra (Surface c) (firstArcTensor c q) := chartAffineContractionAlgebra c q i hi
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  (Local.BaseRing c) ⊗[Surface c] firstArcTensor c q

instance secondCompletedArcTensor_commRing : CommRing (secondCompletedArcTensor c q i hi) := by
  letI : Algebra (Surface c) (firstArcTensor c q) := chartAffineContractionAlgebra c q i hi
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  exact inferInstanceAs (CommRing ((Local.BaseRing c) ⊗[Surface c] firstArcTensor c q))

def completedTargetToSecondArcTensor : Local.BaseRing c →+* secondCompletedArcTensor c q i hi := by
  letI : Algebra (Surface c) (firstArcTensor c q) := chartAffineContractionAlgebra c q i hi
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : SMulCommClass (Surface c) (Surface c) (Local.BaseRing c) :=
    ⟨fun a b x => by
      simp only [Algebra.smul_def]
      ac_rfl⟩
  exact (Algebra.TensorProduct.includeLeft :
    Local.BaseRing c →ₐ[Surface c] (Local.BaseRing c) ⊗[Surface c] firstArcTensor c q).toRingHom

def firstArcToSecondArcTensor : firstArcTensor c q →+* secondCompletedArcTensor c q i hi := by
  letI : Algebra (Surface c) (firstArcTensor c q) := chartAffineContractionAlgebra c q i hi
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  exact (Algebra.TensorProduct.includeRight :
    firstArcTensor c q →ₐ[Surface c] (Local.BaseRing c) ⊗[Surface c] firstArcTensor c q).toRingHom

#print axioms completedTargetToSecondArcTensor
#print axioms firstArcToSecondArcTensor

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
