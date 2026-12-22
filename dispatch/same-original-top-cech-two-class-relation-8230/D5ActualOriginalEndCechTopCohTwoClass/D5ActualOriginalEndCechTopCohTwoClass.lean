import D5ActualOriginalEndSheafTopPositiveCoh

/-! An actual closed degree-two cochain represents its class in the
already-defined original top positive Coh at index one. The relation
is exactly subtraction by the actual degree-one boundary. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K] (T : (literalSixChartScheme K).Modules)

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

local notation "dN" => nativeD5OriginalEndSheafTopDifferential K T

abbrev nativeD5OriginalEndCechTopBoundaryTwo :
    Submodule (chartRing (⊤ : (literalSixChartScheme K).Opens)) (LinearMap.ker (dN 2)) :=
  (LinearMap.range (dN 1)).comap (LinearMap.ker (dN 2)).subtype

theorem nativeD5OriginalEndCechTopCohTwo_eq_raw :
    nativeD5OriginalEndSheafTopPositiveCoh K T 1 =
      Quotient (Submodule.quotientRel (nativeD5OriginalEndCechTopBoundaryTwo K T)) := rfl

def nativeD5OriginalEndCechTopCohTwoClass (z : LinearMap.ker (dN 2)) :
    nativeD5OriginalEndSheafTopPositiveCoh K T 1 :=
  cast (nativeD5OriginalEndCechTopCohTwo_eq_raw K T).symm
    (Submodule.Quotient.mk (p := nativeD5OriginalEndCechTopBoundaryTwo K T) z)

theorem nativeD5OriginalEndCechTopCohTwoClass_eq_of_boundary
    (x y : LinearMap.ker (dN 2))
    (e : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)
    (h : dN 1 e = y.val - x.val) :
    nativeD5OriginalEndCechTopCohTwoClass K T y =
      nativeD5OriginalEndCechTopCohTwoClass K T x := by
  let B := nativeD5OriginalEndCechTopBoundaryTwo K T
  have hm : y - x ∈ B := by
    change y.val - x.val ∈ LinearMap.range (dN 1)
    exact ⟨e, h⟩
  have he : Submodule.Quotient.mk (p := B) y = Submodule.Quotient.mk (p := B) x :=
    (Submodule.Quotient.eq B).2 hm
  exact congrArg (cast (nativeD5OriginalEndCechTopCohTwo_eq_raw K T).symm) he

#print axioms nativeD5OriginalEndCechTopCohTwo_eq_raw
#print axioms nativeD5OriginalEndCechTopCohTwoClass_eq_of_boundary
end HigherReconstruction.D5ActualAffine
end
