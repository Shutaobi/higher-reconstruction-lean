import HigherReconstruction.OddRoofDRFixedSumCut

/-! Compose the actual fixed bidegree projections with tensor maps in either order. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open Finset DiscChart InvariantCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 130000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (P : Palette k I) (W : ℕ)
local notation "G₀" => TargetAction.Degree P W
local notation "J" => fixed (k:=k) G₀
local notation "V" => Carrier P W

theorem pairProjection_tensorMap (l r : ℕ) (F H : V →ₗ[k] V) (t : V ⊗[k] V) :
    pairProjection P W l r (TensorProduct.map F H t) =
      TensorProduct.map ((projection P W l).comp F) ((projection P W r).comp H) t := by
  rw [pairProjection,← LinearMap.comp_apply,← TensorProduct.map_comp]

theorem map_pairProjection {l r l' r' : ℕ}
    (F : J l' →ₗ[k] J l) (H : J r' →ₗ[k] J r) (t : V ⊗[k] V) :
    TensorProduct.map F H (pairProjection P W l' r' t) =
      TensorProduct.map (F.comp (projection P W l')) (H.comp (projection P W r')) t := by
  rw [pairProjection,← LinearMap.comp_apply,← TensorProduct.map_comp]


#print axioms pairProjection_tensorMap
#print axioms map_pairProjection
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
