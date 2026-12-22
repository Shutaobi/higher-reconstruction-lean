import D5ActualOriginalOldSameUEndDegreeTwoTranslateAugmentation

/-! On the literal second-cokernel carrier the raw quotient relation
reads z-z' in the image of q₁. The reverse representative for z uses
-z, because the verified total comparison reads the negative vertical
class. The same section witnessing z-z' translates -z to -z'. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

private theorem degreeTwo_neg_add_sub {A : Type u} [AddGroup A] (x y : A) :
    -x + (x - y) = -y := by
  rw [sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add]

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (P : NativeActualModuleInjectiveCokernelColumn
  (nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoNegativeRepresentativeTranslate
    (z z' : chartSections V (cokernel P.2.1.f))
    (a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
    (s : chartSections V P.2.1.J)
    (hs : ((cokernel.π P.2.1.f).val.app (op V) s : chartSections V (cokernel P.2.1.f)) =
      z - z')
    (ha : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a =
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V (-z)) :
    nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0
        (a + nativeD5OriginalCechSectionAugmentation K P.2.1.J V s) =
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V (-z') ∧
    nativeD5OriginalCechSectionDifferential K P.2.1.J V 0
        (a + nativeD5OriginalCechSectionAugmentation K P.2.1.J V s) =
      nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a := by
  let v : chartSections V (cokernel P.2.1.f) := (cokernel.π P.2.1.f).val.app (op V) s
  have hs' : -z + v = -z' := by
    calc
      _ = -z + (z - z') := congrArg (fun w : chartSections V (cokernel P.2.1.f) =>
        -z + w) hs
      _ = _ := degreeTwo_neg_add_sub z z'
  have h := nativeD5OriginalOldSameUEnd_degreeTwoTranslateAugmentation K U P V (-z) a s ha
  exact ⟨h.1.trans (congrArg (fun w : chartSections V (cokernel P.2.1.f) =>
    nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V w) hs'), h.2⟩

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoNegativeRepresentativeTranslate
end HigherReconstruction.D5ActualAffine
end
