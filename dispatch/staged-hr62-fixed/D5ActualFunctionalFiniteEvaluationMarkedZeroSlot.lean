import D5ActualFunctionalFiniteEvaluationMorphism
import D5ActualMeetFunctionalRankOneMarkedComposite

/-! The literal zero inclusion of finite evaluation for the augmented
dual family, evaluated at the original unit section j(1), is the
actual meet End of p₀ ≫ j. This is the same free mark on every open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {T : X.Modules} {r : ℕ}
variable (W : X.Opens)
variable (p₀ : T ⟶ nativeStructureModule X) (j : nativeStructureModule X ⟶ T)
variable (p : Fin r → (T ⟶ nativeStructureModule X))

theorem nativeActualFunctionalFiniteEvaluation_markedZeroSlot :
    ((nativeActualFunctionalFiniteEvaluation (Fin.cons p₀ p)).val.app (op W)
      ((nativeActualFunctionalFiniteSourceInclusion T (0 : Fin (r + 1))).val.app (op W)
        (j.val.app (op W) (1 : chartRing W))) : End (nativeActualMeetCoefficientSheaf W T)) =
      nativeActualMeetCoefficientModuleMap W (p₀ ≫ j) := by
  let φ := nativeActualFunctionalFiniteEvaluation (Fin.cons p₀ p)
  let i := nativeActualFunctionalFiniteSourceInclusion T (0 : Fin (r + 1))
  let m : chartSections W T := j.val.app (op W) (1 : chartRing W)
  have hi : i ≫ φ = nativeActualFunctionalRankOneMorphism p₀ := by
    calc
      _ = nativeActualFunctionalRankOneMorphism (Fin.cons p₀ p (0 : Fin (r + 1))) :=
        nativeActualFunctionalFiniteEvaluation_inclusion (Fin.cons p₀ p) (0 : Fin (r + 1))
      _ = _ := congrArg nativeActualFunctionalRankOneMorphism (Fin.cons_zero p₀ p)
  calc
    _ = ((i ≫ φ).val.app (op W) m : End (nativeActualMeetCoefficientSheaf W T)) := rfl
    _ = (nativeActualFunctionalRankOneMorphism p₀).val.app (op W) m :=
      congrArg (fun g : T ⟶ nativeActualMeetEndModuleSheaf T => g.val.app (op W) m) hi
    _ = nativeActualMeetFunctionalRankOne W p₀ m :=
      nativeActualFunctionalRankOneMorphism_sections W p₀ m
    _ = _ := nativeActualMeetFunctionalRankOne_unitSection W p₀ j

#print axioms nativeActualFunctionalFiniteEvaluation_markedZeroSlot
end HigherReconstruction.D5ActualAffine
end
