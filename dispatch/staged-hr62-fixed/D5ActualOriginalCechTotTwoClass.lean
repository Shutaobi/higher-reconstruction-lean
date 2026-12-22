import D5ActualOriginalCechTotDegreeThreeTerms
import HigherReconstruction.D5GeoCechPositive

/-! Put the literal original D₁,D₂ into the existing Čech Coh
constructor, considered additively over ℤ. This carrier is cycles
modulo the boundaries lying in the cycles; D₂D₁=0, proved separately,
identifies it with ordinary total H². No comparison is used here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {E : (literalSixChartScheme K).Modules}
variable (P : NativeActualModuleInjectiveCokernelColumn E)
variable (next : InjectivePresentation (cokernel P.2.2.f))
variable (V : (literalSixChartScheme K).Opens)
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

abbrev nativeD5OriginalCechTotDOneInt :
    NativeD5OriginalCechTotDegreeOne K P V →ₗ[ℤ] NativeD5OriginalCechTotDegreeTwo K P V :=
  (nativeD5OriginalCechTotDifferentialOne K P V).toIntLinearMap

abbrev nativeD5OriginalCechTotDTwoInt :
    NativeD5OriginalCechTotDegreeTwo K P V →ₗ[ℤ] NativeD5OriginalCechTotDegreeThree K P next V :=
  (nativeD5OriginalCechTotDifferentialTwo K P next V).toIntLinearMap

abbrev NativeD5OriginalCechTotTwoCycle :=
  LinearMap.ker (nativeD5OriginalCechTotDTwoInt K P next V)

abbrev nativeD5OriginalCechTotTwoBoundary :
    Submodule ℤ (NativeD5OriginalCechTotTwoCycle K P next V) :=
  (LinearMap.range (nativeD5OriginalCechTotDOneInt K P V)).comap
    (LinearMap.ker (nativeD5OriginalCechTotDTwoInt K P next V)).subtype

abbrev NativeD5OriginalCechTotTwoCoh :=
  Coh (nativeD5OriginalCechTotDOneInt K P V) (nativeD5OriginalCechTotDTwoInt K P next V)

def nativeD5OriginalCechTotTwoClass (z : NativeD5OriginalCechTotTwoCycle K P next V) :
    NativeD5OriginalCechTotTwoCoh K P next V :=
  Submodule.Quotient.mk (p := nativeD5OriginalCechTotTwoBoundary K P next V) z

theorem nativeD5OriginalCechTotTwoClass_eq_iff_boundary
    (x y : NativeD5OriginalCechTotTwoCycle K P next V) :
    nativeD5OriginalCechTotTwoClass K P next V y =
      nativeD5OriginalCechTotTwoClass K P next V x ↔
    y.val - x.val ∈ Set.range (nativeD5OriginalCechTotDifferentialOne K P V) := by
  let B := nativeD5OriginalCechTotTwoBoundary K P next V
  change Submodule.Quotient.mk (p := B) y = Submodule.Quotient.mk (p := B) x ↔ y - x ∈ B
  exact Submodule.Quotient.eq B

#print axioms nativeD5OriginalCechTotTwoClass
#print axioms nativeD5OriginalCechTotTwoClass_eq_iff_boundary
end HigherReconstruction.D5ActualAffine
end
