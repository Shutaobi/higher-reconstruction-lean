import D5ActualOriginalEndCechTopCohTwoClass
import D5ActualCechQuotientAddEquiv
import D5ActualCechNamedQuotientTypeTransport

/-! Addition on the actual named top degree-two Čech quotient is
lifted from its very same raw quotient. The projection from the
original cycle kernel reads the addition on representatives. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

private theorem actualDegreeTwo_cast_add {A B : Type u} (h : A = B) (a : Add B) (x y : B) :
    cast h.symm (@Add.add B a x y) =
      @Add.add A (actualTypeTransportAdd h a) (cast h.symm x) (cast h.symm y) := by
  cases h
  rfl

variable (K : Type u) [Field K] [CharZero K] (T : (literalSixChartScheme K).Modules)

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

local notation "dN" => nativeD5OriginalEndSheafTopDifferential K T

abbrev NativeD5OriginalEndCechTopCohTwoRaw :=
  Quotient (Submodule.quotientRel (nativeD5OriginalEndCechTopBoundaryTwo K T))

def nativeD5OriginalEndCechTopCohTwoRawAdd : Add (NativeD5OriginalEndCechTopCohTwoRaw K T) :=
  actualCohAdd (dN 1) (dN 2)

def nativeD5OriginalEndCechTopCohTwoAdd : Add (nativeD5OriginalEndSheafTopPositiveCoh K T 1) :=
  actualTypeTransportAdd (nativeD5OriginalEndCechTopCohTwo_eq_raw K T)
    (nativeD5OriginalEndCechTopCohTwoRawAdd K T)

theorem nativeD5OriginalEndCechTopCohTwoClass_add (x y : LinearMap.ker (dN 2)) :
    nativeD5OriginalEndCechTopCohTwoClass K T (x + y) =
      @Add.add _ (nativeD5OriginalEndCechTopCohTwoAdd K T)
        (nativeD5OriginalEndCechTopCohTwoClass K T x) (nativeD5OriginalEndCechTopCohTwoClass K T y) := by
  let B := nativeD5OriginalEndCechTopBoundaryTwo K T
  let Q := NativeD5OriginalEndCechTopCohTwoRaw K T
  let qAdd : Add Q := nativeD5OriginalEndCechTopCohTwoRawAdd K T
  let h : nativeD5OriginalEndSheafTopPositiveCoh K T 1 = Q :=
    nativeD5OriginalEndCechTopCohTwo_eq_raw K T
  let q (z : LinearMap.ker (dN 2)) : Q := Submodule.Quotient.mk (p := B) z
  have hq : q (x + y) = @Add.add Q qAdd (q x) (q y) := rfl
  change cast h.symm (q (x + y)) =
    @Add.add _ (actualTypeTransportAdd h qAdd) (cast h.symm (q x)) (cast h.symm (q y))
  exact (congrArg (cast h.symm) hq).trans (actualDegreeTwo_cast_add h qAdd (q x) (q y))

#print axioms nativeD5OriginalEndCechTopCohTwoAdd
#print axioms nativeD5OriginalEndCechTopCohTwoClass_add
end HigherReconstruction.D5ActualAffine
end
