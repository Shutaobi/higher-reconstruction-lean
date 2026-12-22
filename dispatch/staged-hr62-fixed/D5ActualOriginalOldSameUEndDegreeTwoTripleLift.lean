import D5ActualModuleInjectiveCokernelColumn
import D5ActualOriginalCechSectionCoefficientMorphism
import D5ActualModuleCokernelSectionPreimage
import D5ActualNamedOldClosureCanonicalChosenUnit
import D5ActualMeetEndModuleSheaf

/-! The first literal cokernel kills the boundary of the chosen pair
cochain b. Section exactness on each original triple supplies its
preimage in the actual original End sheaf. -/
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

theorem nativeD5OriginalOldSameUEnd_degreeTwoTripleLift
    (b : NativeD5OriginalCechSectionSlots K P.1.J V 1)
    (hk : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 2
      (nativeD5OriginalCechSectionDifferential K P.1.J V 1 b) = 0) :
    ∃ c : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2,
      nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c =
        nativeD5OriginalCechSectionDifferential K P.1.J V 1 b := by
  let E := nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)
  let j : E ⟶ P.1.J := P.1.f
  letI : Mono j := P.1.mono
  let w : NativeD5OriginalCechSectionSlots K P.1.J V 2 :=
    nativeD5OriginalCechSectionDifferential K P.1.J V 1 b
  have lift (s : Intersection 6 2) :
      ∃ x : NativeD5OriginalCechSectionCoefficient K E V s.val,
        nativeD5OriginalCechCoefficientOnMorphism K j V s.val x = w s := by
    let W := nativeD5OriginalCechWindow K V s.val
    let y : chartSections W P.1.J := w s
    have hy : (cokernel.π j).val.app (op W) y = 0 :=
      (nativeD5OriginalCechCoefficientOnMorphism_read K (cokernel.π j) V s.val y).symm.trans
        (congrFun hk s)
    have hx : ∃ x : chartSections W E, j.val.app (op W) x = y :=
      @nativeActualModuleCokernel_sectionPreimage (literalSixChartScheme K)
        E P.1.J j (inferInstance : Mono j) (op W) y hy
    obtain ⟨x, h⟩ := hx
    exact ⟨x, (nativeD5OriginalCechCoefficientOnMorphism_read K j V s.val x).trans h⟩
  choose c hc using lift
  exact ⟨c, funext hc⟩

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoTripleLift
end HigherReconstruction.D5ActualAffine
end
