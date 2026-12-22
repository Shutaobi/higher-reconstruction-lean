import HigherReconstruction.OddRoofDRFixedSumBasic
import HigherReconstruction.OddRoofDRIndexedCutBoundary

/-! Project the binary Leibniz boundary on the actual normalized fixed target. -/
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

theorem binary_boundary_projected (l r : ℕ) (t : V ⊗[k] V) :
    pairProjection P W l r
      ((TensorProduct.map (totalBinary P W) id₀ +
        TensorProduct.map (totalParity P W) (totalBinary P W)) t) =
      TensorProduct.map (binaryFixed P W l) (LinearMap.id : J r →ₗ[k] J r)
        (pairProjection P W (l+1) r t) +
        TensorProduct.map (parityFixed G₀ l) (binaryFixed P W r) (pairProjection P W l (r+1) t) :=
  IndexedTensor.boundary_projected (k:=k) (fun n => ↥(J n))
    (totalBinary P W) (totalParity P W) (l:=l) (r:=r) (a:=l+1) (b:=r+1)
    (binaryFixed P W l) (binaryFixed P W r) (parityFixed G₀ l)
    (projection_totalBinary P W l) (projection_totalBinary P W r)
    (projection_gradeFamily P W (parityFixed G₀) l) t

#print axioms binary_boundary_projected
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
