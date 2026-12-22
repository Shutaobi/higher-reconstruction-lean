import HigherReconstruction.DiagonalWickRows

/-!
# All corrected-only products, including every contraction order

On the raw End algebra, project(lift x · lift y) is precisely an ordered
Wick product on the actual specialized Koszul exterior algebra. On
cycles every nontrivial contraction contributes a genuine boundary.
-/
namespace HigherReconstruction.DiagonalWick
noncomputable section
open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts CorrectedLiftProduct
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights
open KoszulWick KoszulHessianProduct
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (F : P k I)

def onlyCorrected (v : MixedVectors k I) : Prop :=
  ∃ z : TargetVectors k I, v = cVectorLift z

def targetList : List (DualPair (Target k I) (TargetVectors k I)) :=
  channels (fun i => LinearMap.proj i) (targetRow F) (order I)

omit [CharZero k] in
theorem corrected_pure (x : Ext (Target k I) (TargetVectors k I)) :
    Word onlyCorrected (cLiftExterior x) :=
  Word.image _ _ (fun v => ⟨v,rfl⟩) _

theorem wick_specializes (x y : Ext (Target k I) (TargetVectors k I)) :
    cProjectExterior
      (mix (channels sel (test F) (order I)) (cLiftExterior x) (cLiftExterior y)) =
    mix (targetList F) x y := by
  have h : ∀ i (v : MixedVectors k I), onlyCorrected v →
      targetRow F i (cVectorProject v) = specialize (test F i v) := by
    rintro i _ ⟨z,rfl⟩
    rw [cVector_left_inv,rows_all]
  have he := project_mix onlyCorrected specialize cVectorProject sel (test F)
    (fun i => LinearMap.proj i) (targetRow F) (fun i v _ => sel_project i v) h
    (order I) _ _ (corrected_pure x) (corrected_pure y)
  change _ = mix (targetList F) (cProjectExterior (cLiftExterior x))
    (cProjectExterior (cLiftExterior y)) at he
  rwa [exterior_left_inv,exterior_left_inv] at he

theorem projectEnd_all_lifts (x y : Ext (Target k I) (TargetVectors k I)) :
    projectEnd F (liftEnd F x * liftEnd F y) = mix (targetList F) x y := by
  have he := endSymbol_product period (corr (embedPotential F))
    (channels sel (test F) (order I)) (rows_mixed F) (liftEnd F x) (liftEnd F y)
  change diagonalSymbol F _ = mix _ (diagonalSymbol F (liftEnd F x))
    (diagonalSymbol F (liftEnd F y)) at he
  rw [projectEnd,he,liftEnd,liftEnd,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply,wick_specializes]

omit [CharZero k] in
theorem right_null (i : Option I) (y : Ext (Target k I) (TargetVectors k I))
    (hy : c (row (diagonalWeight F)) y = 0) :
    ∃ z, c (row (diagonalWeight F)) z = c (targetRow F i) y := by
  cases i with
  | none =>
    exact ⟨0,by simp [targetRow,c]⟩
  | some i =>
    exact row_boundary (deriv (k := k)) (diagonalWeight F) (scale k I) (weights_exact F) i y hy

theorem projectEnd_cycle_product (x y : Ext (Target k I) (TargetVectors k I))
    (hx : c (row (diagonalWeight F)) x = 0) (hy : c (row (diagonalWeight F)) y = 0) :
    ∃ z, c (row (diagonalWeight F)) z = projectEnd F (liftEnd F x * liftEnd F y) - x*y := by
  rw [projectEnd_all_lifts]
  apply mix_diff_boundary _ _ _ x y hx hy
  intro p hp v hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact right_null F i v hv

#print axioms wick_specializes
#print axioms projectEnd_all_lifts
#print axioms right_null
#print axioms projectEnd_cycle_product
end
end HigherReconstruction.DiagonalWick
