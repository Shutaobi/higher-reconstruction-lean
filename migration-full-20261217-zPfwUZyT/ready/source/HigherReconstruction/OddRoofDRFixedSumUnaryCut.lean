import HigherReconstruction.OddRoofDRFixedSumUnaryBoundary
import HigherReconstruction.OddRoofDRIndexedUnaryCutGlue

/-! Exact translated cuts of the actual normalized fixed endpoint, including the off-length and unit cases. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open Finset DiscChart InvariantCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 130000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (P : Palette k I) (W : ℕ)
local notation "G₀" => TargetAction.Degree P W
local notation "J" => fixed (k:=k) G₀
local notation "V" => Carrier P W

local notation "id₀" => (LinearMap.id : V →ₗ[k] V)
variable [CharZero k]

theorem totalUnary_coLeibniz :
    (deconcat P W).comp (totalUnary P W) =
      ((TensorProduct.map (totalUnary P W) id₀ +
        TensorProduct.map (totalParity P W) (totalUnary P W)) :
          (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)).comp (deconcat P W) :=
  IndexedTensor.unary_coLeibniz_of_reads (k:=k) (fun m => ↥(J m)) (fixedFamily P W)
    (totalUnary P W) (totalParity P W) (unaryFixed P W) (parityFixed G₀)
    (totalUnary_at P W) (unary_boundary_projected P W)
    (fun l r z => unaryFixed_deconcat P W (l:=l) (r:=r) z)

#print axioms totalUnary_coLeibniz
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
