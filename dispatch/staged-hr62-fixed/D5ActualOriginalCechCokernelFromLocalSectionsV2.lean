import D5ActualOriginalCechSectionCoefficientMorphism
import D5ActualOriginalCechSectionAugmentationZero

/-! Turn local surjectivity of the literal quotient section maps on the
original singleton windows into the actual degree-zero auxiliary cochain.
The hypothesis is just section lifting, not a Čech or derived statement. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]
variable {E I : (literalSixChartScheme K).Modules} (j : E ⟶ I)
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechCokernelSingletonLifts_of_localSections
    (z : chartSections V (cokernel j))
    (surj : ∀ s : Intersection 6 0,
      let W := nativeD5OriginalCechWindow K V s.val
      Function.Surjective (fun x : chartSections W I => (cokernel.π j).val.app (op W) x)) :
    ∃ b : NativeD5OriginalCechSectionSlots K I V 0,
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b =
        nativeD5OriginalCechSectionAugmentation K (cokernel j) V z := by
  let a := nativeD5OriginalCechSectionAugmentation K (cokernel j) V z
  have hlift (s : Intersection 6 0) :
      ∃ x : NativeD5OriginalCechSectionCoefficient K I V s.val,
        nativeD5OriginalCechCoefficientOnMorphism K (cokernel.π j) V s.val x = a s := by
    obtain ⟨x, hx⟩ := surj s (a s)
    exact ⟨x, (nativeD5OriginalCechCoefficientOnMorphism_read K (cokernel.π j) V s.val x).trans hx⟩
  choose b hb using hlift
  exact ⟨b, funext hb⟩

#print axioms nativeD5OriginalCechCokernelSingletonLifts_of_localSections
end HigherReconstruction.D5ActualAffine
end
