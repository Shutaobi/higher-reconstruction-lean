import D5ActualModuleInjectiveCokernelColumn
import D5ActualOriginalCechSectionCoefficientMorphismLaws
import D5ActualOriginalCechSectionAugmentationZero
import D5ActualNamedOldClosureCanonicalChosenUnit
import D5ActualMeetEndModuleSheaf

/-! Translating the global Q₂ section by a section in the image of q₁
translates the I₁ zero-cochain by an actual augmentation. Its
differential is unchanged, so the same pair and triple cochains still
satisfy their original witness equations. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (P : NativeActualModuleInjectiveCokernelColumn
  (nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoTranslateAugmentation
    (z₂ : chartSections V (cokernel P.2.1.f))
    (a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
    (s : chartSections V P.2.1.J)
    (ha : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a =
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z₂) :
    let v : chartSections V (cokernel P.2.1.f) := (cokernel.π P.2.1.f).val.app (op V) s
    nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0
        (a + nativeD5OriginalCechSectionAugmentation K P.2.1.J V s) =
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V
        (z₂ + v) ∧
    nativeD5OriginalCechSectionDifferential K P.2.1.J V 0
        (a + nativeD5OriginalCechSectionAugmentation K P.2.1.J V s) =
      nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a := by
  let q := cokernel.π P.2.1.f
  let v : chartSections V (cokernel P.2.1.f) := q.val.app (op V) s
  let x : NativeD5OriginalCechSectionSlots K P.2.1.J V 0 :=
    nativeD5OriginalCechSectionAugmentation K P.2.1.J V s
  have hx : nativeD5OriginalCechCochainsOnMorphism K q V 0 x =
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V v :=
    nativeD5OriginalCechCochainsOnMorphism_augmentation K V q s
  have hz : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 x = 0 :=
    LinearMap.congr_fun (nativeD5OriginalCechSectionDifferential_comp_augmentation_zero K P.2.1.J V) s
  constructor
  · calc
      _ = nativeD5OriginalCechCochainsOnMorphism K q V 0 a +
          nativeD5OriginalCechCochainsOnMorphism K q V 0 x :=
        map_add (nativeD5OriginalCechCochainsOnMorphism K q V 0) a x
      _ = nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z₂ +
          nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V v :=
        congrArg₂ (fun y w : NativeD5OriginalCechSectionSlots K (cokernel P.2.1.f) V 0 =>
          y + w) ha hx
      _ = _ := (map_add (nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V) z₂ v).symm
  · calc
      _ = nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a +
          nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 x :=
        map_add (nativeD5OriginalCechSectionDifferential K P.2.1.J V 0) a x
      _ = nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a + 0 :=
        congrArg (fun w : NativeD5OriginalCechSectionSlots K P.2.1.J V 1 =>
          nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a + w) hz
      _ = _ := add_zero _

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoTranslateAugmentation
end HigherReconstruction.D5ActualAffine
end
