import D5ActualOriginalOldSameUEndDegreeTwoQ2Boundary
import D5ActualOriginalOldSameUEndDegreeTwoForwardVerticalAugment

/-! Two choices of the forward primitives for the same boundary value
give the same class in the literal Q₂ section quotient. This requires
horizontal exactness only for I₀ in degree one. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

private theorem degreeTwo_map_sub_concordance {A B C : Type*}
    [AddGroup A] [AddGroup B] [AddGroup C] (f : A →+ C) (g : B →+ C)
    (x x' : A) (y y' : B) (h : f x = g y) (h' : f x' = g y') :
    f (x' - x) = g (y' - y) :=
  (map_sub f x' x).trans
    ((congrArg₂ (fun s t : C => s - t) h' h).trans (map_sub g y' y).symm)

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (P : NativeActualModuleInjectiveCokernelColumn
  (nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoForwardSameCycleDifference
    (b b' : NativeD5OriginalCechSectionSlots K P.1.J V 1)
    (a a' : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
    (z z' : chartSections V (cokernel P.2.1.f))
    (rowExact : Function.Exact (nativeD5OriginalCechSectionDifferential K P.1.J V 0)
      (nativeD5OriginalCechSectionDifferential K P.1.J V 1))
    (hb : nativeD5OriginalCechSectionDifferential K P.1.J V 1 b' =
      nativeD5OriginalCechSectionDifferential K P.1.J V 1 b)
    (ha : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b)
    (ha' : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a' =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b')
    (hz : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a =
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z)
    (hz' : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a' =
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z') :
    ∃ s : chartSections V P.2.1.J,
      ((cokernel.π P.2.1.f).val.app (op V) s : chartSections V (cokernel P.2.1.f)) = z' - z := by
  let db := nativeD5OriginalCechSectionDifferential K P.1.J V 1
  let da := nativeD5OriginalCechSectionDifferential K P.2.1.J V 0
  let q : P.2.1.J ⟶ cokernel P.2.1.f := cokernel.π P.2.1.f
  let F := nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1
  let Q := nativeD5OriginalCechCochainsOnMorphism K q V 0
  let A := nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V
  let x : NativeD5OriginalCechSectionSlots K P.1.J V 1 := b' - b
  let y : NativeD5OriginalCechSectionSlots K P.2.1.J V 0 := a' - a
  let w : chartSections V (cokernel P.2.1.f) := z' - z
  have hx : db x = 0 := (map_sub db b' b).trans (sub_eq_zero.mpr hb)
  have hy : da y = F x :=
    degreeTwo_map_sub_concordance da.toAddMonoidHom F a a' b b' ha ha'
  have hw : Q y = A w :=
    degreeTwo_map_sub_concordance Q A.toAddMonoidHom a a' z z' hz hz'
  have hv := nativeD5OriginalOldSameUEnd_degreeTwoForwardVerticalAugment K U P V y w hw
  exact nativeD5OriginalOldSameUEnd_degreeTwoQ2Boundary K U P V x y w rowExact hx hy hv

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoForwardSameCycleDifference
end HigherReconstruction.D5ActualAffine
end
