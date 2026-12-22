import HigherReconstruction.DiagonalSymbolFinite
import HigherReconstruction.CompletedMixedHomology

/-!
# The exact literal corrected-symbol projection

This version is simultaneously the projection from the completed
resolution and the left inverse used in the Wick calculation.
-/
namespace HigherReconstruction.DiagonalSymbolProjection
noncomputable section
open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights
open CompletedReductionBase CompletedMixedHomology PairedExteriorReduction
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (F : P k I)

theorem base_exact : Exact (aDot (k := k) (I := I)) (base specialize (V k I)) := by
  have h (x : BaseCarrier k I) : SemilinearExterior.map specialize (base specialize (V k I)) x =
      (baseReduction (k := k) (I := I)).proj x := by
    rw [base_apply,baseReduction_apply]
    rfl
  intro x hx hk
  rw [h] at hk
  obtain ⟨y,hy,hz⟩ := (baseReduction (k := k) (I := I)).kernel_exact _ hx hk
  exact ⟨y,hy,by rwa [h]⟩

omit [CharZero k] in
theorem keep_eq (x : SourceVectors k I × (CompletedMixedCoordinates.Index I → S k I)) :
    cVectorProject (srcEquiv x) =
      tgtEquiv (keep specialize (SourceVectors k I) (Fintype.card (Option I)) x) := by
  funext i
  rw [cVectorProject_apply]
  change specialize (row (srcCoords x.2) (Pi.single i 1)) = _
  rw [row_basis]
  rfl

theorem erase_exact : Exact (symbolWeight F) cVectorProject := by
  have h := Exact.finite (base_exact (k := k) (I := I)) _ (finiteRow F)
  have hh := Exact.transport srcEquiv tgtEquiv cVectorProject keep_eq h
  rwa [source_inverse_weight] at hh

set_option maxHeartbeats 740000 in
set_option synthInstance.maxHeartbeats 90000 in
theorem project_exact (x : Ops (S k I) (SourceVectors k I))
    (hx : delta (DDelta (embedPotential F)) x = 0) (hz : projectEnd F x = 0) :
    ∃ y, delta (DDelta (embedPotential F)) y = x ∧ projectEnd F y = 0 := by
  obtain ⟨z,hz,h0⟩ := erase_exact F (diagonalSymbol F x)
    (by rw [← diagonalSymbol_chain,hx,(diagonalSymbol F).map_zero]) hz
  refine ⟨(diagonalSymbol F).symm z,?_,?_⟩
  · apply (diagonalSymbol F).injective
    rw [diagonalSymbol_chain,LinearEquiv.apply_symm_apply,hz]
  · rw [projectEnd,LinearEquiv.apply_symm_apply]
    exact h0

set_option maxHeartbeats 840000 in
set_option synthInstance.maxHeartbeats 98000 in
def literalReduction : Reduction (specialize (k := k) (I := I))
    (delta (DDelta (embedPotential F))) (contract (row (diagonalWeight F))) where
  proj := (cProjectExterior (k := k) (I := I)).toAddMonoidHom.comp (diagonalSymbol F).toLinearMap.toAddMonoidHom
  scalar r x := by
    change projectEnd F (r • x) = specialize r • projectEnd F x
    rw [projectEnd,map_smul,cProjectExterior,SemilinearExterior.map_scalar]
    rfl
  chain x := (projectEnd_chain F x).symm
  onto y := ⟨liftEnd F y,project_liftEnd F y⟩
  kernel_exact := project_exact F

theorem project_reflects (x : Ops (S k I) (SourceVectors k I))
    (hx : delta (DDelta (embedPotential F)) x = 0)
    (y : Ext (Target k I) (TargetVectors k I))
    (hy : contract (row (diagonalWeight F)) y = projectEnd F x) :
    ∃ z, delta (DDelta (embedPotential F)) z = x :=
  reflect_boundary (literalReduction F) (endDelta_square (embedPotential F)) x hx y hy

#print axioms erase_exact
#print axioms project_exact
#print axioms literalReduction
#print axioms project_reflects
end
end HigherReconstruction.DiagonalSymbolProjection
