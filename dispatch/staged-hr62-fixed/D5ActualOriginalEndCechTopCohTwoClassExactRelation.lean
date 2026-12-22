import D5ActualOriginalEndCechTopCohTwoClass

/-! Equality of classes in the literal original degree-two Čech
quotient reads an actual degree-one boundary of the same End sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

private theorem degreeTwo_uncast {A B : Type u} (h : A = B) {x y : A}
    (e : cast h x = cast h y) : x = y := by
  cases h
  exact e

variable (K : Type u) [Field K] [CharZero K] (T : (literalSixChartScheme K).Modules)

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

local notation "dN" => nativeD5OriginalEndSheafTopDifferential K T

theorem nativeD5OriginalEndCechTopCohTwoClass_eq_iff_boundary
    (x y : LinearMap.ker (dN 2)) :
    nativeD5OriginalEndCechTopCohTwoClass K T y =
      nativeD5OriginalEndCechTopCohTwoClass K T x ↔
    ∃ e : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1,
      dN 1 e = y.val - x.val := by
  constructor
  · intro h
    unfold nativeD5OriginalEndCechTopCohTwoClass at h
    let B := nativeD5OriginalEndCechTopBoundaryTwo K T
    have hq : Submodule.Quotient.mk (p := B) y = Submodule.Quotient.mk (p := B) x :=
      degreeTwo_uncast (nativeD5OriginalEndCechTopCohTwo_eq_raw K T).symm h
    have hm : y - x ∈ B := (Submodule.Quotient.eq B).mp hq
    change y.val - x.val ∈ LinearMap.range (dN 1) at hm
    exact hm
  · rintro ⟨e, he⟩
    exact nativeD5OriginalEndCechTopCohTwoClass_eq_of_boundary K T x y e he

#print axioms nativeD5OriginalEndCechTopCohTwoClass_eq_iff_boundary
end HigherReconstruction.D5ActualAffine
end
