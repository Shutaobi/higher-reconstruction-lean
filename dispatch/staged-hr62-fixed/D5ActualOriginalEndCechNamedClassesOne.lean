import D5ActualOriginalEndCechNamedQuotientAddOne

/-! On each actual cycle class the degree-one additive equivalence
reads exactly e₁. The explicit casts identify the same named cohorts
with their literal quotients; there is no new choice of class map. -/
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
local notation "hN" => nativeD5EndCechNamedCohOne_eq_raw K T
local notation "hO" => nativeD5EndCechOrderedNamedCohOne_eq_raw K T

def nativeD5EndCechNamedCohOneClass (x : LinearMap.ker (dN 1)) :
    nativeD5OriginalEndSheafTopPositiveCoh K T 0 :=
  cast (hN).symm (Submodule.Quotient.mk (p := D₁) x)

def nativeD5EndCechOrderedNamedCohOneClass (x : LinearMap.ker (dO 1)) :
    nativeD5OriginalEndCechOrderedPositiveCoh K T 0 :=
  cast (hO).symm (Submodule.Quotient.mk (p := D₂) x)

theorem nativeD5EndCechNamedCohOneClass_read (x : LinearMap.ker (dN 1)) :
    cast (hN) (nativeD5EndCechNamedCohOneClass K T x) = Submodule.Quotient.mk (p := D₁) x :=
  actualTypeTransportCast_back (hN) (Submodule.Quotient.mk (p := D₁) x)

theorem nativeD5EndCechOrderedNamedCohOneClass_read (x : LinearMap.ker (dO 1)) :
    cast (hO) (nativeD5EndCechOrderedNamedCohOneClass K T x) =
      Submodule.Quotient.mk (p := D₂) x :=
  actualTypeTransportCast_back (hO) (Submodule.Quotient.mk (p := D₂) x)

#print axioms nativeD5EndCechNamedCohOneClass_read
#print axioms nativeD5EndCechOrderedNamedCohOneClass_read
end HigherReconstruction.D5ActualAffine
end
