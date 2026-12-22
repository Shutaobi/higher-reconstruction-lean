import D5ActualOriginalSameUExtQuotientArrow

/-! A split of the actual quotient reads the original equation on
the first coordinate, with the very same T augmentation. We do not
assume a split exists here: that is the separate same-U Karmazyn cut. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

theorem nativeD5OriginalSameUExtSplitting_fstEquation
    (j : T ⟶ nativeD5OriginalSameUExtTwistedKernel K T c)
    (hj : j ≫ nativeD5OriginalSameUExtQuotient K T c = 𝟙 T) :
    (j ≫ nativeD5OriginalSameUExtTwistedKernel_fst K T c) ≫ nativeD5OriginalCechModuleDifferential K T 0 =
      nativeD5OriginalCechModuleAugmentation K T ≫ nativeD5OriginalSameUExtTwistMorph K T c := by
  let p := nativeD5OriginalSameUExtTwistedKernel_snd K T c
  let q := nativeD5OriginalSameUExtQuotient K T c
  let a := nativeD5OriginalCechModuleAugmentation K T
  let L := nativeD5OriginalSameUExtTwistMorph K T c
  calc
    _ = j ≫ (p ≫ L) := by rw [Category.assoc, nativeD5OriginalSameUExtTwistedKernel_left_eq]
    _ = (j ≫ (q ≫ a)) ≫ L := by rw [nativeD5OriginalSameUExtQuotient_aug, Category.assoc]
    _ = _ := by rw [← Category.assoc j q a, hj, Category.id_comp]

#print axioms nativeD5OriginalSameUExtSplitting_fstEquation
end HigherReconstruction.D5ActualAffine
end
