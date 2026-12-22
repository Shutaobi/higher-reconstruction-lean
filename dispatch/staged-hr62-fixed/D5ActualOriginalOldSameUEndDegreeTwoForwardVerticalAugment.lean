import D5ActualOriginalOldSameUEndDegreeTwoAugmentationBoundary

/-! The positive read of the actual final vertical component. This
lemma concerns the untwisted augment of Γm₂; the total comparison's
minus sign is separate. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (P : NativeActualModuleInjectiveCokernelColumn
  (nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoForwardVerticalAugment
    (a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
    (z : chartSections V (cokernel P.2.1.f))
    (h : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a =
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z) :
    nativeD5OriginalCechSectionAugmentation K P.2.2.J V (P.2.2.f.val.app (op V) z) =
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a := by
  let m : cokernel P.2.1.f ⟶ P.2.2.J := P.2.2.f
  let q : P.2.1.J ⟶ cokernel P.2.1.f := cokernel.π P.2.1.f
  calc
    _ = nativeD5OriginalCechCochainsOnMorphism K m V 0
        (nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z) :=
      (nativeD5OriginalCechCochainsOnMorphism_augmentation K V m z).symm
    _ = nativeD5OriginalCechCochainsOnMorphism K m V 0
        (nativeD5OriginalCechCochainsOnMorphism K q V 0 a) :=
      congrArg (fun w : NativeD5OriginalCechSectionSlots K (cokernel P.2.1.f) V 0 =>
        nativeD5OriginalCechCochainsOnMorphism K m V 0 w) h.symm
    _ = _ := (nativeD5OriginalCechCochainsOnMorphism_comp K V q m 0 a).symm

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoForwardVerticalAugment
end HigherReconstruction.D5ActualAffine
end
