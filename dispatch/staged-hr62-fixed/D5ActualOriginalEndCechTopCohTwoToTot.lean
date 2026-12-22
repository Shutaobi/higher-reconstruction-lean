import D5ActualOriginalCechTotTwoRepresentatives
import D5ActualOriginalEndCechTopCohTwoClassExactRelation

/-! Descend beta from the exact old End cohomology at index one into
the original total quotient. Its source is the existing named Coh,
not a second additive presentation of the old Čech complex. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

private def originalTwoNamedQuotientLift {A X Y : Type u} {s : Setoid A}
    (h : X = Quotient s) (f : A → Y)
    (well : ∀ x y, s.r x y → f x = f y) (q : X) : Y :=
  Quotient.lift f well (cast h q)

private theorem originalTwoNamedQuotientLift_read {A X Y : Type u} {s : Setoid A}
    (h : X = Quotient s) (f : A → Y)
    (well : ∀ x y, s.r x y → f x = f y) (z : A) :
    originalTwoNamedQuotientLift h f well (cast h.symm (Quotient.mk s z)) = f z := by
  cases h
  rfl

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (P : NativeActualModuleInjectiveCokernelColumn (nativeActualMeetEndModuleSheaf T))
variable (next : InjectivePresentation (cokernel P.2.2.f))

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

def nativeD5OriginalEndCechTopTotBetaTwoClass
    (z : LinearMap.ker (nativeD5OriginalEndSheafTopDifferential K T 2)) :
    NativeD5OriginalCechTotTwoCoh K P next ⊤ :=
  nativeD5OriginalCechTotTwoClass K P next ⊤
    (nativeD5OriginalCechTotBetaTwoCycle K P next ⊤ z.val (LinearMap.mem_ker.mp z.property))

theorem nativeD5OriginalEndCechTopTotBetaTwoClass_respects
    (x y : LinearMap.ker (nativeD5OriginalEndSheafTopDifferential K T 2))
    (h : (Submodule.quotientRel (nativeD5OriginalEndCechTopBoundaryTwo K T)).r x y) :
    nativeD5OriginalEndCechTopTotBetaTwoClass K T P next x =
      nativeD5OriginalEndCechTopTotBetaTwoClass K T P next y := by
  let B := nativeD5OriginalEndCechTopBoundaryTwo K T
  have hraw : Submodule.Quotient.mk (p := B) x = Submodule.Quotient.mk (p := B) y :=
    Quotient.sound h
  have hc : nativeD5OriginalEndCechTopCohTwoClass K T x =
      nativeD5OriginalEndCechTopCohTwoClass K T y :=
    congrArg (cast (nativeD5OriginalEndCechTopCohTwo_eq_raw K T).symm) hraw
  obtain ⟨e, he⟩ :=
    (nativeD5OriginalEndCechTopCohTwoClass_eq_iff_boundary K T y x).1 hc
  exact nativeD5OriginalCechTotBetaTwoClass_eq_of_boundary K P next ⊤ y.val x.val
    (LinearMap.mem_ker.mp y.property) (LinearMap.mem_ker.mp x.property) e he

def nativeD5OriginalEndCechTopCohTwoToTot :
    nativeD5OriginalEndSheafTopPositiveCoh K T 1 → NativeD5OriginalCechTotTwoCoh K P next ⊤ :=
  originalTwoNamedQuotientLift (nativeD5OriginalEndCechTopCohTwo_eq_raw K T)
    (nativeD5OriginalEndCechTopTotBetaTwoClass K T P next)
    (nativeD5OriginalEndCechTopTotBetaTwoClass_respects K T P next)

theorem nativeD5OriginalEndCechTopCohTwoToTot_read
    (z : LinearMap.ker (nativeD5OriginalEndSheafTopDifferential K T 2)) :
    nativeD5OriginalEndCechTopCohTwoToTot K T P next
      (nativeD5OriginalEndCechTopCohTwoClass K T z) =
      nativeD5OriginalEndCechTopTotBetaTwoClass K T P next z :=
  originalTwoNamedQuotientLift_read (nativeD5OriginalEndCechTopCohTwo_eq_raw K T)
    (nativeD5OriginalEndCechTopTotBetaTwoClass K T P next)
    (nativeD5OriginalEndCechTopTotBetaTwoClass_respects K T P next) z

#print axioms nativeD5OriginalEndCechTopTotBetaTwoClass_respects
#print axioms nativeD5OriginalEndCechTopCohTwoToTot
#print axioms nativeD5OriginalEndCechTopCohTwoToTot_read
end HigherReconstruction.D5ActualAffine
end
