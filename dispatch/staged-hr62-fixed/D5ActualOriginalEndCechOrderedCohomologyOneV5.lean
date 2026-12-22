import D5ActualOriginalEndCechOrderedRawQuotientAddOne

/-! All arithmetic is on the literal cycle quotients. Only their
identifications with the original named cohomology types are used
here, transporting the exact quotient addition and e₁ class read. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

private def actualCohTransportAdd {A B : Type*} (h : A = B) (b : Add B) : Add A :=
  h.symm ▸ b

private def actualCohTransportAddEquiv {A B : Type*} (h : A = B) (b : Add B) :
    @AddEquiv A B (actualCohTransportAdd h b) b := by
  cases h
  exact @AddEquiv.refl A b

private theorem actualCohTransportAddEquiv_apply {A B : Type*} (h : A = B)
    (b : Add B) (x : A) : actualCohTransportAddEquiv h b x = cast h x := by
  cases h
  rfl

private theorem actualCohTransportAddEquiv_symm_apply {A B : Type*} (h : A = B)
    (b : Add B) (y : B) : (actualCohTransportAddEquiv h b).symm y = cast h.symm y := by
  cases h
  rfl

private theorem actualCohTransportCast_same {A : Type*} (h : A = A) (x : A) : cast h x = x := by
  rw [show h = rfl from Subsingleton.elim _ _]
  rfl

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

local notation "dN" => nativeD5OriginalEndSheafTopDifferential K T
local notation "D₁" => nativeD5OriginalEndCechBoundarySubmoduleOne K T
local notation "D₂" => nativeD5OriginalEndCechOrderedBoundarySubmoduleOne K T
local notation "eZ" => nativeD5OriginalEndCechOrderedCycleOne K T

private theorem nativeCohOneNamed_eq_raw :
    nativeD5OriginalEndSheafTopPositiveCoh K T 0 = NativeD5EndCechRawCohOne K T := by
  delta nativeD5OriginalEndSheafTopPositiveCoh
  rfl

private theorem orderedCohOneNamed_eq_raw :
    nativeD5OriginalEndCechOrderedPositiveCoh K T 0 = NativeD5EndCechOrderedRawCohOne K T := by
  delta nativeD5OriginalEndCechOrderedPositiveCoh
  rfl

local notation "eN" => actualCohTransportAddEquiv (nativeCohOneNamed_eq_raw K T)
  (nativeD5EndCechRawCohOneAdd K T)
local notation "eO" => actualCohTransportAddEquiv (orderedCohOneNamed_eq_raw K T)
  (nativeD5EndCechOrderedRawCohOneAdd K T)

def nativeD5OriginalEndCechOrderedDegreeOneEquiv :
    @AddEquiv
      (nativeD5OriginalEndSheafTopPositiveCoh K T 0)
      (nativeD5OriginalEndCechOrderedPositiveCoh K T 0)
      (actualCohTransportAdd (nativeCohOneNamed_eq_raw K T) (nativeD5EndCechRawCohOneAdd K T))
      (actualCohTransportAdd (orderedCohOneNamed_eq_raw K T) (nativeD5EndCechOrderedRawCohOneAdd K T)) :=
  (eN.trans (nativeD5OriginalEndCechDegreeOneRawAddEquiv K T)).trans (eO).symm

theorem nativeD5OriginalEndCechOrderedDegreeOneEquiv_mk (x : LinearMap.ker (dN 1)) :
    nativeD5OriginalEndCechOrderedDegreeOneEquiv K T (Submodule.Quotient.mk (p := D₁) x) =
      Submodule.Quotient.mk (p := D₂) (eZ x) := by
  change (eO).symm (nativeD5OriginalEndCechDegreeOneRawAddEquiv K T
    (eN (Submodule.Quotient.mk (p := D₁) x))) = _
  rw [actualCohTransportAddEquiv_apply, actualCohTransportAddEquiv_symm_apply]
  rw [actualCohTransportCast_same (A := NativeD5EndCechRawCohOne K T)
    (nativeCohOneNamed_eq_raw K T), nativeD5OriginalEndCechDegreeOneRawAddEquiv_mk]
  exact actualCohTransportCast_same (A := NativeD5EndCechOrderedRawCohOne K T)
    (orderedCohOneNamed_eq_raw K T).symm _

#print axioms nativeD5OriginalEndCechOrderedDegreeOneEquiv
#print axioms nativeD5OriginalEndCechOrderedDegreeOneEquiv_mk
end HigherReconstruction.D5ActualAffine
end
