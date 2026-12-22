import D5ActualModuleInjectiveCokernelColumn
import D5ActualOriginalCechSectionCoefficientMorphism
import D5ActualModuleMonoSectionInjectivity
import D5ActualOriginalCechSectionDifferentialSquare
import D5ActualNamedOldClosureCanonicalChosenUnit
import D5ActualMeetEndModuleSheaf

/-! The degree-two lift is closed: the genuine next ordered differential
commutes with the original inclusion, and its composite on I₀ is zero.
Section-level injectivity then separates all actual fourfold slots. -/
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

theorem nativeD5OriginalOldSameUEnd_degreeTwoTriple_closed
    (b : NativeD5OriginalCechSectionSlots K P.1.J V 1)
    (c : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2)
    (hc : nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c =
      nativeD5OriginalCechSectionDifferential K P.1.J V 1 b) :
    nativeD5OriginalCechSectionDifferential K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2 c = 0 := by
  let E := nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)
  let j : E ⟶ P.1.J := P.1.f
  letI : Mono j := P.1.mono
  let w : NativeD5OriginalCechSectionSlots K E V 3 :=
    nativeD5OriginalCechSectionDifferential K E V 2 c
  have hn : nativeD5OriginalCechCochainsOnMorphism K j V 3 w =
      nativeD5OriginalCechSectionDifferential K P.1.J V 2
        (nativeD5OriginalCechCochainsOnMorphism K j V 2 c) :=
    nativeD5OriginalCechCochainsOnMorphism_differential K j V 2 c
  have hsq : nativeD5OriginalCechSectionDifferential K P.1.J V 2
      (nativeD5OriginalCechSectionDifferential K P.1.J V 1 b) = 0 :=
    LinearMap.congr_fun (nativeD5OriginalCechSectionDifferential_square K P.1.J V 1) b
  have hz : nativeD5OriginalCechCochainsOnMorphism K j V 3 w = 0 :=
    hn.trans ((congrArg (fun x : NativeD5OriginalCechSectionSlots K P.1.J V 2 =>
      nativeD5OriginalCechSectionDifferential K P.1.J V 2 x) hc).trans hsq)
  change w = 0
  funext s
  let W := nativeD5OriginalCechWindow K V s.val
  let y : chartSections W E := w s
  have hy : j.val.app (op W) y = 0 :=
    (nativeD5OriginalCechCoefficientOnMorphism_read K j V s.val y).symm.trans
      (congrFun hz s)
  exact nativeActualModuleMono_sectionInjective j (op W)
    (hy.trans ((j.val.app (op W)).hom.map_zero).symm)

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoTriple_closed
end HigherReconstruction.D5ActualAffine
end
