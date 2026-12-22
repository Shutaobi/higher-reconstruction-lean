import D5ActualOriginalCechTotDegreeTwoTerms
import D5ActualOriginalOldSameUEndDegreeTwoSignedRead
import D5ActualOriginalOldSameUEndDegreeTwoRepresentation
import D5ActualInjectiveColumnSecondCokernelTail

/-! The two actual degree-two images of a single original witness
differ by a boundary from the actual signed D₁. Its alpha operand is
the very cycle used by the shifted-column negative class, not an
arbitrary section with the same numerical sign. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

private theorem originalTotBoundarySwap {A : Type u} [AddCommGroup A] (x y z : A)
    (h : x - y = z) : y = x - z :=
  (sub_sub_cancel x y).symm.trans (congrArg (fun w : A => x - w) h)

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (P : NativeActualModuleInjectiveCokernelColumn
  (nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)))
variable (next : InjectivePresentation (cokernel P.2.2.f))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoTotAlphaBeta_boundary
    (c : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2)
    (z : chartSections V (cokernel P.2.1.f))
    (r : nativeD5OriginalCechDegreeTwoRepresentsOn K P V z c) :
    let k := (P.secondCokernelTail next).firstCokernelSectionsIntoKernel (op V) (-z)
    nativeD5OriginalCechTotBetaTwo K P V c - nativeD5OriginalCechTotAlphaTwo K P V k.val ∈
      Set.range (nativeD5OriginalCechTotDifferentialOne K P V) := by
  unfold nativeD5OriginalCechDegreeTwoRepresentsOn at r
  obtain ⟨a, b, hq, ha, hb⟩ := r
  let k := (P.secondCokernelTail next).firstCokernelSectionsIntoKernel (op V) (-z)
  let α := nativeD5OriginalCechTotAlphaTwo K P V
  let β := nativeD5OriginalCechTotBetaTwo K P V
  let D := nativeD5OriginalCechTotDifferentialOne K P V
  have hread : β c - D (b, a) = α (-(P.2.2.f.val.app (op V) z)) :=
    nativeD5OriginalOldSameUEnd_degreeTwoSignedCokernel_read K U P V c b a hb ha z hq.symm
  have ht : α k.val = α (-(P.2.2.f.val.app (op V) z)) :=
    congrArg (fun x : chartSections V P.2.2.J => α x)
      (P.secondCokernelTail_negativeSection_read next (op V) z)
  exact ⟨(b, a), originalTotBoundarySwap (β c) (D (b, a)) (α k.val)
    (hread.trans ht.symm)⟩

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoTotAlphaBeta_boundary
end HigherReconstruction.D5ActualAffine
end
