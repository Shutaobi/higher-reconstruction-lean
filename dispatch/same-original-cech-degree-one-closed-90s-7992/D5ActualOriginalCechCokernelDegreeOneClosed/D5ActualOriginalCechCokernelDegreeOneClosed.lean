import D5ActualOriginalCechCokernelSingletonLifts
import D5ActualOriginalCechSectionDifferentialSquare
import D5ActualModuleMonoSectionInjectivity

/-! The degree-one witness of a lifted actual quotient section is
closed in the same signed original Čech complex: apply the original
monomorphism on each triple, then evaluate the original d² identity. -/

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

theorem nativeD5OriginalCechCokernelSingletonLifts_degreeOne_closed
    (b : NativeD5OriginalCechSectionSlots K I V 0)
    (c : NativeD5OriginalCechSectionSlots K E V 1)
    (hc : nativeD5OriginalCechCochainsOnMorphism K j V 1 c =
      nativeD5OriginalCechSectionDifferential K I V 0 b) :
    nativeD5OriginalCechSectionDifferential K E V 1 c = 0 := by
  let d := nativeD5OriginalCechSectionDifferential K E V 1 c
  have hz : nativeD5OriginalCechCochainsOnMorphism K j V 2 d = 0 := by
    change nativeD5OriginalCechCochainsOnMorphism K j V 2
      (nativeD5OriginalCechSectionDifferential K E V 1 c) = 0
    rw [nativeD5OriginalCechCochainsOnMorphism_differential, hc]
    exact LinearMap.congr_fun (nativeD5OriginalCechSectionDifferential_square K I V 0) b
  change d = 0
  funext s
  let W := nativeD5OriginalCechWindow K V s.val
  have hs : j.val.app (op W) (d s) = 0 :=
    (nativeD5OriginalCechCoefficientOnMorphism_read K j V s.val (d s)).symm.trans (congrFun hz s)
  exact nativeActualModuleMono_sectionInjective j (op W)
    (hs.trans ((j.val.app (op W)).hom.map_zero).symm)

theorem nativeD5OriginalCechCokernelSingletonLifts_closedDegreeOne
    (z : chartSections V (cokernel j)) (b : NativeD5OriginalCechSectionSlots K I V 0)
    (hb : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b =
      nativeD5OriginalCechSectionAugmentation K (cokernel j) V z) :
    ∃ c : NativeD5OriginalCechSectionSlots K E V 1,
      nativeD5OriginalCechCochainsOnMorphism K j V 1 c =
          nativeD5OriginalCechSectionDifferential K I V 0 b ∧
        nativeD5OriginalCechSectionDifferential K E V 1 c = 0 := by
  obtain ⟨c, hc⟩ := nativeD5OriginalCechCokernelSingletonLifts_liftDegreeOne K j V z b hb
  exact ⟨c, hc, nativeD5OriginalCechCokernelSingletonLifts_degreeOne_closed K j V b c hc⟩

#print axioms nativeD5OriginalCechCokernelSingletonLifts_degreeOne_closed
#print axioms nativeD5OriginalCechCokernelSingletonLifts_closedDegreeOne
end HigherReconstruction.D5ActualAffine
end
