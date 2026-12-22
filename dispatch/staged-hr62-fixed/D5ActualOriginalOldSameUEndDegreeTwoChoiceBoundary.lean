import D5ActualOriginalOldSameUEndDegreeTwoChoiceHorizontal
import D5ActualModuleCokernelSectionPreimage
import D5ActualOriginalCechSectionDifferentialSquare

/-! The q₀-killed corrected pair difference lifts through the literal
original End inclusion. Its actual next differential is the difference
of the two original triple representatives. -/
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

theorem nativeD5OriginalOldSameUEnd_degreeTwoChoiceBoundary
    (b b' : NativeD5OriginalCechSectionSlots K P.1.J V 1)
    (c c' : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2)
    (t : NativeD5OriginalCechSectionSlots K P.1.J V 0)
    (hc : nativeD5OriginalCechSectionDifferential K P.1.J V 1 b =
      nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c)
    (hc' : nativeD5OriginalCechSectionDifferential K P.1.J V 1 b' =
      nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c')
    (hk : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 1
      (b' - b - nativeD5OriginalCechSectionDifferential K P.1.J V 0 t) = 0) :
    ∃ e : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 1,
      nativeD5OriginalCechSectionDifferential K
        (nativeActualMeetEndModuleSheaf
          ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 1 e =
          c' - c := by
  let E := nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)
  let j : E ⟶ P.1.J := P.1.f
  letI : Mono j := P.1.mono
  let D := nativeD5OriginalCechSectionDifferential K P.1.J V 1
  let v := nativeD5OriginalCechSectionDifferential K P.1.J V 0 t
  let w : NativeD5OriginalCechSectionSlots K P.1.J V 1 := b' - b - v
  have lift (s : Intersection 6 1) :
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
    obtain ⟨x, hx⟩ := hx
    exact ⟨x, (nativeD5OriginalCechCoefficientOnMorphism_read K j V s.val x).trans hx⟩
  choose e h using lift
  have he : nativeD5OriginalCechCochainsOnMorphism K j V 1 e = w := funext h
  have hv : D v = 0 :=
    LinearMap.congr_fun (nativeD5OriginalCechSectionDifferential_square K P.1.J V 0) t
  have hw : D w = D b' - D b := by
    calc
      _ = D (b' - b) - D v := map_sub D (b' - b) v
      _ = (D b' - D b) - 0 := congrArg₂
        (fun x y : NativeD5OriginalCechSectionSlots K P.1.J V 2 => x - y)
        (map_sub D b' b) hv
      _ = _ := sub_zero _
  let f := nativeD5OriginalCechCochainsOnMorphism K j V 2
  have heq : f (nativeD5OriginalCechSectionDifferential K E V 1 e) = f (c' - c) := by
    calc
      _ = D (nativeD5OriginalCechCochainsOnMorphism K j V 1 e) :=
        nativeD5OriginalCechCochainsOnMorphism_differential K j V 1 e
      _ = D w := congrArg (fun x : NativeD5OriginalCechSectionSlots K P.1.J V 1 => D x) he
      _ = D b' - D b := hw
      _ = f c' - f c := congrArg₂
        (fun x y : NativeD5OriginalCechSectionSlots K P.1.J V 2 => x - y) hc' hc
      _ = _ := (map_sub f c' c).symm
  exact ⟨e, nativeD5OriginalCechCochainsOnMorphism_injective_of_mono K j V 2 heq⟩

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoChoiceBoundary
end HigherReconstruction.D5ActualAffine
end
