import D5ActualModuleInjectiveCokernelColumn
import D5ActualOriginalCechSectionCoefficientMorphism
import D5ActualModuleCokernelSectionPreimage
import D5ActualOriginalCechAnchorAugmentedMinusOne
import D5ActualNamedOldClosureCanonicalChosenUnit
import D5ActualMeetEndModuleSheaf

/-! Two lifts of the same section of Q₂ differ by the image of an
actual Q₁ zero-cochain on the original singletons. Lifting this
Q₁ cochain through q₀ is a separate local surjectivity condition. -/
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

theorem nativeD5OriginalOldSameUEnd_degreeTwoSingletonDifferenceLift
    (z₂ : chartSections V (cokernel P.2.1.f))
    (a a' : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
    (ha : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a =
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z₂)
    (ha' : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a' =
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z₂) :
    ∃ u₁ : NativeD5OriginalCechSectionSlots K (cokernel P.1.f) V 0,
      nativeD5OriginalCechCochainsOnMorphism K P.2.1.f V 0 u₁ = a' - a := by
  let m : cokernel P.1.f ⟶ P.2.1.J := P.2.1.f
  letI : Mono m := P.2.1.mono
  let q := cokernel.π m
  let w : NativeD5OriginalCechSectionSlots K P.2.1.J V 0 := a' - a
  let g := nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z₂
  have hz : nativeD5OriginalCechCochainsOnMorphism K q V 0 w = 0 := by
    calc
      _ = nativeD5OriginalCechCochainsOnMorphism K q V 0 a' -
          nativeD5OriginalCechCochainsOnMorphism K q V 0 a :=
        map_sub (nativeD5OriginalCechCochainsOnMorphism K q V 0) a' a
      _ = g - g := congrArg₂
        (fun x y : NativeD5OriginalCechSectionSlots K (cokernel m) V 0 => x - y) ha' ha
      _ = 0 := sub_self g
  have lift (s : Intersection 6 0) :
      ∃ x : NativeD5OriginalCechSectionCoefficient K (cokernel P.1.f) V s.val,
        nativeD5OriginalCechCoefficientOnMorphism K m V s.val x = w s := by
    let W := nativeD5OriginalCechWindow K V s.val
    let y : chartSections W P.2.1.J := w s
    have hy : q.val.app (op W) y = 0 :=
      (nativeD5OriginalCechCoefficientOnMorphism_read K q V s.val y).symm.trans (congrFun hz s)
    have hx : ∃ x : chartSections W (cokernel P.1.f), m.val.app (op W) x = y :=
      @nativeActualModuleCokernel_sectionPreimage (literalSixChartScheme K)
        (cokernel P.1.f) P.2.1.J m (inferInstance : Mono m) (op W) y hy
    obtain ⟨x, hx⟩ := hx
    exact ⟨x, (nativeD5OriginalCechCoefficientOnMorphism_read K m V s.val x).trans hx⟩
  choose u₁ hu using lift
  exact ⟨u₁, funext hu⟩

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoSingletonDifferenceLift
end HigherReconstruction.D5ActualAffine
end
