import D5ActualMeetMorphismInsideAdditive
import D5ActualStructureModuleRankOnePointwise

/-! A genuine finite local retract of the original module from copies
of the structure sheaf, expressed on the actual meet coefficient
sheaves. Evaluating its one categorical split gives the split on each
original smaller open, not separate choices of sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators
universe u v
variable {X : Scheme.{u}} (T : X.Modules) (W : X.Opens)

structure NativeActualMeetFiniteStructureRetract (I : Type v) [Fintype I] where
  inclusion (j : I) : nativeActualMeetCoefficientSheaf W T ⟶
    nativeActualMeetCoefficientSheaf W (nativeStructureModule X)
  projection (j : I) : nativeActualMeetCoefficientSheaf W (nativeStructureModule X) ⟶
    nativeActualMeetCoefficientSheaf W T
  split : (∑ j, inclusion j ≫ projection j) = 𝟙 (nativeActualMeetCoefficientSheaf W T)

variable {T W} {I : Type v} [Fintype I] {V : X.Opens}

theorem NativeActualMeetFiniteStructureRetract.sections_split
    (F : NativeActualMeetFiniteStructureRetract T W I) (h : V ≤ W) (x : chartSections V T) :
    (∑ j, nativeActualMeetMorphismInside (F.projection j) h
      (nativeActualMeetMorphismInside (F.inclusion j) h x)) = x := by
  let ev := nativeActualMeetMorphismInsideAddHom (M := T) (T := T) h
  calc
    _ = ∑ j, nativeActualMeetMorphismInside (F.inclusion j ≫ F.projection j) h x := by
      apply Finset.sum_congr rfl
      intro j _
      exact (nativeActualMeetMorphismInside_comp_apply (F.inclusion j) (F.projection j) h x).symm
    _ = nativeActualMeetMorphismInside (∑ j, F.inclusion j ≫ F.projection j) h x := by
      change (∑ j, ev (F.inclusion j ≫ F.projection j) x) =
        ev (∑ j, F.inclusion j ≫ F.projection j) x
      rw [map_sum, LinearMap.sum_apply]
    _ = nativeActualMeetMorphismInside (𝟙 (nativeActualMeetCoefficientSheaf W T)) h x :=
      congrArg
        (fun g : nativeActualMeetCoefficientSheaf W T ⟶ nativeActualMeetCoefficientSheaf W T =>
          nativeActualMeetMorphismInside g h x) F.split
    _ = x := nativeActualMeetMorphismInside_id_apply h x

#print axioms NativeActualMeetFiniteStructureRetract.sections_split
end HigherReconstruction.D5ActualAffine
end
