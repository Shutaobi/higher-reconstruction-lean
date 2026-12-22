import D5ActualOriginalCechSectionCoefficientMorphism
import D5ActualOriginalCechSectionAugmentationZero
import D5ActualModuleCokernelSectionPreimage

/-! In the true original signed Čech complex, if a section of the
ordinary quotient admits the given singleton lifts, the differential
of those lifts comes from a degree-one cochain of the original kernel.
This is the inverse-direction ordinary witness; its closedness is a
separate use of sectionwise injectivity. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]
variable {E I : (literalSixChartScheme K).Modules} (j : E ⟶ I) [Mono j]
variable (V : (literalSixChartScheme K).Opens)

omit [Mono j] in
theorem nativeD5OriginalCechCokernelSingletonLifts_boundaryKilled
    (z : chartSections V (cokernel j)) (b : NativeD5OriginalCechSectionSlots K I V 0)
    (hb : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b =
      nativeD5OriginalCechSectionAugmentation K (cokernel j) V z) :
    nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 1
      (nativeD5OriginalCechSectionDifferential K I V 0 b) = 0 := by
  rw [nativeD5OriginalCechCochainsOnMorphism_differential, hb]
  exact LinearMap.congr_fun
    (nativeD5OriginalCechSectionDifferential_comp_augmentation_zero K (cokernel j) V) z

theorem nativeD5OriginalCechCokernelSingletonLifts_liftDegreeOne
    (z : chartSections V (cokernel j)) (b : NativeD5OriginalCechSectionSlots K I V 0)
    (hb : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b =
      nativeD5OriginalCechSectionAugmentation K (cokernel j) V z) :
    ∃ c : NativeD5OriginalCechSectionSlots K E V 1,
      nativeD5OriginalCechCochainsOnMorphism K j V 1 c =
        nativeD5OriginalCechSectionDifferential K I V 0 b := by
  let w := nativeD5OriginalCechSectionDifferential K I V 0 b
  have hz := nativeD5OriginalCechCokernelSingletonLifts_boundaryKilled K j V z b hb
  have h (s : Intersection 6 1) :
      ∃ x : NativeD5OriginalCechSectionCoefficient K E V s.val,
        nativeD5OriginalCechCoefficientOnMorphism K j V s.val x = w s := by
    let W := nativeD5OriginalCechWindow K V s.val
    let q := cokernel.π j
    have hs : q.val.app (op W) (w s) = 0 :=
      (nativeD5OriginalCechCoefficientOnMorphism_read K q V s.val (w s)).symm.trans (congrFun hz s)
    obtain ⟨x, hx⟩ := nativeActualModuleCokernel_sectionPreimage j (op W) (w s) hs
    exact ⟨x, (nativeD5OriginalCechCoefficientOnMorphism_read K j V s.val x).trans hx⟩
  choose c hc using h
  exact ⟨c, funext hc⟩

#print axioms nativeD5OriginalCechCokernelSingletonLifts_boundaryKilled
#print axioms nativeD5OriginalCechCokernelSingletonLifts_liftDegreeOne
end HigherReconstruction.D5ActualAffine
end
