import D5ActualOriginalCechTotTwoClass
import D5ActualOriginalCechTotAlphaTwoClosed
import D5ActualOriginalCechTotBetaTwoClosed
import D5ActualOriginalCechTotBetaTwoBoundary

/-! Literal representatives for the old vertical and signed original
Čech classes in the same total-cycle carrier. Beta sends the actual
original boundary to the existing literal primitive (C¹(j)e,0). -/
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


def nativeD5OriginalCechTotBetaTwoCycle (c : NativeD5OriginalCechSectionSlots K E V 2)
    (hc : nativeD5OriginalCechSectionDifferential K E V 2 c = 0) :
    NativeD5OriginalCechTotTwoCycle K P next V :=
  ⟨nativeD5OriginalCechTotBetaTwo K P V c,
    nativeD5OriginalCechTotBetaTwo_closed K P next V c hc⟩

def nativeD5OriginalCechTotAlphaTwoCycle
    (k : LinearMap.ker ((P.secondCokernelTail next).d₁.val.app (op V)).hom) :
    NativeD5OriginalCechTotTwoCycle K P next V :=
  ⟨nativeD5OriginalCechTotAlphaTwo K P V k.val,
    nativeD5OriginalCechTotAlphaTwo_kernel_closed K P next V k⟩

theorem nativeD5OriginalCechTotBetaTwoClass_eq_of_boundary
    (x y : NativeD5OriginalCechSectionSlots K E V 2)
    (hx : nativeD5OriginalCechSectionDifferential K E V 2 x = 0)
    (hy : nativeD5OriginalCechSectionDifferential K E V 2 y = 0)
    (e : NativeD5OriginalCechSectionSlots K E V 1)
    (h : nativeD5OriginalCechSectionDifferential K E V 1 e = y - x) :
    nativeD5OriginalCechTotTwoClass K P next V
        (nativeD5OriginalCechTotBetaTwoCycle K P next V y hy) =
      nativeD5OriginalCechTotTwoClass K P next V
        (nativeD5OriginalCechTotBetaTwoCycle K P next V x hx) := by
  let B := nativeD5OriginalCechTotBetaTwo K P V
  apply (nativeD5OriginalCechTotTwoClass_eq_iff_boundary K P next V _ _).mpr
  change B y - B x ∈ Set.range (nativeD5OriginalCechTotDifferentialOne K P V)
  have hread : B (nativeD5OriginalCechSectionDifferential K E V 1 e) = B y - B x :=
    (congrArg (fun v : NativeD5OriginalCechSectionSlots K E V 2 => B v) h).trans (map_sub B y x)
  exact hread ▸ nativeD5OriginalCechTotBetaTwo_boundary_mem K P V e

#print axioms nativeD5OriginalCechTotBetaTwoCycle
#print axioms nativeD5OriginalCechTotAlphaTwoCycle
#print axioms nativeD5OriginalCechTotBetaTwoClass_eq_of_boundary
end HigherReconstruction.D5ActualAffine
end
