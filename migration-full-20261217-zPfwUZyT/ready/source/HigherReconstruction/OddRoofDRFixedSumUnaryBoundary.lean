import HigherReconstruction.OddRoofDRFixedSumBasic
import HigherReconstruction.OddRoofDRFixedSumTensorReads

/-! Project the unary Leibniz boundary on the actual normalized fixed target. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open Finset DiscChart InvariantCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 130000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (P : Palette k I) (W : ℕ)
local notation "G₀" => TargetAction.Degree P W
local notation "J" => fixed (k:=k) G₀
local notation "V" => Carrier P W

local notation "id₀" => (LinearMap.id : V →ₗ[k] V)
variable [CharZero k]

theorem unary_boundary_projected (l r : ℕ) (t : V ⊗[k] V) :
    pairProjection P W l r
      ((TensorProduct.map (totalUnary P W) id₀ +
        TensorProduct.map (totalParity P W) (totalUnary P W)) t) =
    TensorProduct.map (unaryFixed P W l) (LinearMap.id : J r →ₗ[k] J r)
        (pairProjection P W l r t) +
      TensorProduct.map (parityFixed G₀ l) (unaryFixed P W r) (pairProjection P W l r t) := by
  have hU (i : ℕ) : (projection P W i).comp (totalUnary P W) =
      (unaryFixed P W i).comp (projection P W i) :=
    projection_gradeFamily P W (unaryFixed P W) i
  have hS : (projection P W l).comp (totalParity P W) =
      (parityFixed G₀ l).comp (projection P W l) :=
    projection_gradeFamily P W (parityFixed G₀) l
  calc
    _ = TensorProduct.map ((unaryFixed P W l).comp (projection P W l))
          (projection P W r) t +
        TensorProduct.map ((parityFixed G₀ l).comp (projection P W l))
          ((unaryFixed P W r).comp (projection P W r)) t := by
      rw [LinearMap.add_apply,map_add,pairProjection_tensorMap,pairProjection_tensorMap,
        hU l,hU r,hS,LinearMap.comp_id]
    _ = _ := by
      rw [map_pairProjection,map_pairProjection,LinearMap.id_comp]

#print axioms unary_boundary_projected
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
