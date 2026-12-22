import D5ActualOriginalEndCechOrderedRawQuotientOne
import D5ActualCechQuotientAddEquiv

/-! Additivity on the two raw quotients from the prescribed
representative read. No matching of differently elaborated named
cohomology carriers or implicit Add dictionaries is used. -/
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

def nativeD5EndCechRawCohOneAdd : Add (NativeD5EndCechRawCohOne K T) :=
  actualCohAdd (dN 0) (dN 1)

def nativeD5EndCechOrderedRawCohOneAdd : Add (NativeD5EndCechOrderedRawCohOne K T) :=
  actualCohAdd (dO 0) (dO 1)

def nativeD5OriginalEndCechDegreeOneRawAddEquiv :
    @AddEquiv (NativeD5EndCechRawCohOne K T) (NativeD5EndCechOrderedRawCohOne K T)
      (nativeD5EndCechRawCohOneAdd K T) (nativeD5EndCechOrderedRawCohOneAdd K T) := by
  let F := nativeD5OriginalEndCechDegreeOneRawEquiv K T
  have read (x : LinearMap.ker (dN 1)) :
      F (Submodule.Quotient.mk (p := D₁) x) = Submodule.Quotient.mk (p := D₂) (eZ x) :=
    nativeD5OriginalEndCechDegreeOneRawEquiv_mk K T x
  refine { F with map_add' := ?_ }
  intro x y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective D₁ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective D₁ y
  calc
    _ = F (Submodule.Quotient.mk (p := D₁) (x + y)) := rfl
    _ = Submodule.Quotient.mk (p := D₂) (eZ (x + y)) := read (x + y)
    _ = Submodule.Quotient.mk (p := D₂) (eZ x + eZ y) :=
      congrArg (Submodule.Quotient.mk (p := D₂)) ((eZ).map_add x y)
    _ = Submodule.Quotient.mk (p := D₂) (eZ x) + Submodule.Quotient.mk (p := D₂) (eZ y) := rfl
    _ = _ := congrArg₂ (· + ·) (read x).symm (read y).symm

theorem nativeD5OriginalEndCechDegreeOneRawAddEquiv_mk (x : LinearMap.ker (dN 1)) :
    nativeD5OriginalEndCechDegreeOneRawAddEquiv K T (Submodule.Quotient.mk (p := D₁) x) =
      Submodule.Quotient.mk (p := D₂) (eZ x) :=
  nativeD5OriginalEndCechDegreeOneRawEquiv_mk K T x

#print axioms nativeD5OriginalEndCechDegreeOneRawAddEquiv
#print axioms nativeD5OriginalEndCechDegreeOneRawAddEquiv_mk
end HigherReconstruction.D5ActualAffine
end
