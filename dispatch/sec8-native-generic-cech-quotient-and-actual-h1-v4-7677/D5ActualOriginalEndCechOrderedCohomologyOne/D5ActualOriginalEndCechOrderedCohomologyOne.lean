import D5ActualOriginalEndCechOrderedCycleOne
import D5ActualCechQuotientAddEquiv

/-! The actual degree-one cohomology comparison. It is induced on
the two existing cocycle quotients by the original increasing-tuple
evaluation in degree one. No vanishing, comparison with all tuples,
or derived global-section identification is presumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

local notation "dN" => nativeD5OriginalEndSheafTopDifferential K T
local notation "dO" => nativeD5OriginalEndCechOrderedDifferentialLinear K T
local notation "D₁" => nativeD5OriginalEndCechBoundarySubmoduleOne K T
local notation "D₂" => nativeD5OriginalEndCechOrderedBoundarySubmoduleOne K T
local notation "eZ" => nativeD5OriginalEndCechOrderedCycleOne K T

local instance : Add (nativeD5OriginalEndSheafTopPositiveCoh K T 0) := by
  delta nativeD5OriginalEndSheafTopPositiveCoh
  exact actualCohAdd (dN 0) (dN (0 + 1))

local instance : Add (nativeD5OriginalEndCechOrderedPositiveCoh K T 0) := by
  delta nativeD5OriginalEndCechOrderedPositiveCoh
  exact actualCohAdd (dO 0) (dO (0 + 1))

def nativeD5OriginalEndCechOrderedDegreeOneEquiv :
    nativeD5OriginalEndSheafTopPositiveCoh K T 0 ≃+
      nativeD5OriginalEndCechOrderedPositiveCoh K T 0 := by
  delta nativeD5OriginalEndSheafTopPositiveCoh nativeD5OriginalEndCechOrderedPositiveCoh
  exact actualCohAddEquivOfCycles (dN 0) (dN (0 + 1)) (dO 0) (dO (0 + 1))
    (eZ) (nativeD5OriginalEndCechOrderedCycleOne_relation K T)

theorem nativeD5OriginalEndCechOrderedDegreeOneEquiv_mk (x : LinearMap.ker (dN 1)) :
    nativeD5OriginalEndCechOrderedDegreeOneEquiv K T (Submodule.Quotient.mk (p := D₁) x) =
      Submodule.Quotient.mk (p := D₂) (eZ x) :=
  actualCohAddEquivOfCycles_mk (dN 0) (dN (0 + 1)) (dO 0) (dO (0 + 1))
    (eZ) (nativeD5OriginalEndCechOrderedCycleOne_relation K T) x

#print axioms nativeD5OriginalEndCechOrderedDegreeOneEquiv
#print axioms nativeD5OriginalEndCechOrderedDegreeOneEquiv_mk
end HigherReconstruction.D5ActualAffine
end
