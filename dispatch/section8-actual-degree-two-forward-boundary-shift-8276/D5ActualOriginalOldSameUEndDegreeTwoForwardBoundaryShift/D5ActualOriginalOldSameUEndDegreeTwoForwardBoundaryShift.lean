import D5ActualOriginalOldSameUEndDegreeTwoForwardPrimitives

/-! A genuine degree-one boundary in the original End cochains changes
the I₀ primitive by the image of that degree-one cochain. The I₁
primitive and its Q₂ section do not change. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
private theorem degreeTwo_add_map_sub {A B : Type*} [AddCommGroup A] [AddGroup B]
    (f : A →+ B) (x y : A) : f x + f (y - x) = f y := by
  have h : x + (y - x) = y := by
    rw [sub_eq_add_neg, ← add_assoc, add_comm x y, add_assoc, add_neg_cancel, add_zero]
  exact (map_add f x (y - x)).symm.trans (congrArg (fun z : A => f z) h)

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (P : NativeActualModuleInjectiveCokernelColumn
  (nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoForwardPrimitive_boundaryShift
    (c c' : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2)
    (e : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 1)
    (b : NativeD5OriginalCechSectionSlots K P.1.J V 1)
    (hb : nativeD5OriginalCechSectionDifferential K P.1.J V 1 b =
      nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c)
    (h : nativeD5OriginalCechSectionDifferential K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 1 e = c' - c) :
    let b' : NativeD5OriginalCechSectionSlots K P.1.J V 1 :=
      b + nativeD5OriginalCechCochainsOnMorphism K P.1.f V 1 e
    nativeD5OriginalCechSectionDifferential K P.1.J V 1 b' =
      nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c' ∧
    nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b' =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b := by
  let E := nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)
  let x : NativeD5OriginalCechSectionSlots K P.1.J V 1 :=
    nativeD5OriginalCechCochainsOnMorphism K P.1.f V 1 e
  let F := nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2
  let G := nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1
  let d := nativeD5OriginalCechSectionDifferential K P.1.J V 1
  have hd : d x = F (c' - c) :=
    (nativeD5OriginalCechCochainsOnMorphism_differential K P.1.f V 1 e).symm.trans
      (congrArg (fun w : NativeD5OriginalCechSectionSlots K E V 2 => F w) h)
  have hG : G x = 0 := nativeD5OriginalOldSameUEnd_degreeTwoFirstArrowCompZero K U P V 1 e
  change d (b + x) = F c' ∧ G (b + x) = G b
  constructor
  · calc
      _ = d b + d x := map_add d b x
      _ = F c + F (c' - c) :=
        congrArg₂ (fun y z : NativeD5OriginalCechSectionSlots K P.1.J V 2 => y + z) hb hd
      _ = _ := degreeTwo_add_map_sub F c c'
  · calc
      _ = G b + G x := map_add G b x
      _ = G b + 0 :=
        congrArg (fun y : NativeD5OriginalCechSectionSlots K P.2.1.J V 1 => G b + y) hG
      _ = _ := add_zero _

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoForwardPrimitive_boundaryShift
end HigherReconstruction.D5ActualAffine
end
