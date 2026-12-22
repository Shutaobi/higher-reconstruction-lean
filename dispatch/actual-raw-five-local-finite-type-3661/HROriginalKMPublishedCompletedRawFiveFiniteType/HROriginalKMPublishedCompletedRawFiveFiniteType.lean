import HROriginalKMPublishedCompletedRawFiveGenerators
import Mathlib.RingTheory.FiniteType

/-! Finite type of each actual completed original graph chart over its
exact completed contraction base. Its algebra structure is the named
canonical pushout scalar, and the five generators are the same actual
projective ratios, not generators of a different local model. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalArcChartCompletedRings
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance finiteTypeRawWhole : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance finiteTypeRawDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance finiteTypeRawCut (a : OriginalPublishedFrameIndex) : CommRing (OriginalRawFrameClosureRing K a.1 a.2) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

def originalCompletedChartAlgebra (a : OriginalPublishedFrameIndex) :
    Algebra (Local.BaseRing c) (originalCompletedFiveChartRing K c i hi a) :=
  (completedTargetToSecondArcTensor c (publishedRawFrameWireScalar K a) i hi).toAlgebra

theorem originalCompletedChartAlgebra_scalar (a : OriginalPublishedFrameIndex) :
    letI := originalCompletedChartAlgebra K c i hi a
    algebraMap (Local.BaseRing c) (originalCompletedFiveChartRing K c i hi a) =
      completedTargetToSecondArcTensor c (publishedRawFrameWireScalar K a) i hi := rfl

def originalCompletedChartGeneratorAlgHom (a : OriginalPublishedFrameIndex) :
    letI := originalCompletedChartAlgebra K c i hi a
    MvPolynomial (Option (Fin 4)) (Local.BaseRing c) →ₐ[Local.BaseRing c] originalCompletedFiveChartRing K c i hi a := by
  letI := originalCompletedChartAlgebra K c i hi a
  exact { toRingHom := rawOriginalCompletedFiveRead K c i hi a
          commutes' := rawOriginalCompletedFiveRead_C K c i hi a }

theorem publishedCompletedRawChart_finiteType (a : OriginalPublishedFrameIndex) :
    letI := originalCompletedChartAlgebra K c i hi a
    Algebra.FiniteType (Local.BaseRing c) (originalCompletedFiveChartRing K c i hi a) := by
  letI := originalCompletedChartAlgebra K c i hi a
  exact Algebra.FiniteType.of_surjective (originalCompletedChartGeneratorAlgHom K c i hi a)
    (rawOriginalCompletedFiveRead_surj K c i hi a)

#print axioms originalCompletedChartAlgebra_scalar
#print axioms originalCompletedChartGeneratorAlgHom
#print axioms publishedCompletedRawChart_finiteType
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
