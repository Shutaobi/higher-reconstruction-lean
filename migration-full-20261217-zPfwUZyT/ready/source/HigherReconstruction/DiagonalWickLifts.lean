import HigherReconstruction.DiagonalWickProduct
import HigherReconstruction.DiagonalSymbolActual

/-!
# Direct equality modulo boundaries in End(Δ), for all corrected lifts

The later integer degree checks select a primitive of the required
degree. No multiplicativity assertion is made on arbitrary cochains.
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
open DiagonalSymbolProjection

abbrev Obj (k I : Type*) [Field k] := Ops (S k I) (SourceVectors k I)
abbrev Exterior (k I : Type*) [Field k] := Ext (Target k I) (TargetVectors k I)
abbrev diff := delta (DDelta (embedPotential F))
abbrev koszul := c (row (diagonalWeight F))

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 100000 in
omit [CharZero k] in
theorem project_sub (x y : Obj k I) :
    projectEnd F (x-y) = projectEnd F x - projectEnd F y := by
  unfold projectEnd
  rw [map_sub,map_sub]

theorem closed_project {x : Obj k I} (h : diff F x = 0) :
    koszul F (projectEnd F x) = 0 := by
  change contract (row (diagonalWeight F)) (projectEnd F x) = 0
  rw [projectEnd_chain,show delta (DDelta (embedPotential F)) x = 0 from h,projectEnd,
    (diagonalSymbol F).map_zero,(cProjectExterior (k := k) (I := I)).map_zero]

theorem closed_lift {x : Exterior k I} (h : koszul F x = 0) :
    diff F (liftEnd F x) = 0 := (corrected_cycle_lift F x h).1

theorem recover {x : Obj k I} (h : diff F x = 0) :
    ∃ z, diff F z = x-liftEnd F (projectEnd F x) := by
  obtain ⟨z,hz,_⟩ := project_exact F (x-liftEnd F (projectEnd F x))
    (by rw [map_sub,h,closed_lift F (closed_project F h),sub_zero])
    (by rw [project_sub,project_liftEnd,sub_self])
  exact ⟨z,hz⟩

omit [CharZero k] in
theorem closed_product {x y : Exterior k I} (hx : koszul F x = 0) (hy : koszul F y = 0) :
    koszul F (x*y) = 0 := by
  rw [koszul,c_mul,hx,hy,mul_zero,zero_mul,zero_add]

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem lift_product {x y : Exterior k I} (hx : koszul F x = 0) (hy : koszul F y = 0) :
    ∃ z, diff F z = liftEnd F x * liftEnd F y - liftEnd F (x*y) := by
  obtain ⟨v,hv⟩ := projectEnd_cycle_product F x y hx hy
  have h : diff F (liftEnd F x * liftEnd F y - liftEnd F (x*y)) = 0 := by
    rw [map_sub,closed_lift F (closed_product F hx hy)]
    rw [diff,delta_mul,closed_lift F hx,closed_lift F hy,zero_mul,mul_zero,zero_add,sub_zero]
  apply project_reflects F _ h v
  rw [project_sub,project_liftEnd]
  exact hv

#print axioms closed_project
#print axioms recover
#print axioms lift_product
end
end HigherReconstruction.DiagonalWick
