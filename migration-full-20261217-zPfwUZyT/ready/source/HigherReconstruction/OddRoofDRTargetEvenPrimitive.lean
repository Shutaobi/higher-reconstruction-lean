import HigherReconstruction.OddRoofDRFixedSumCut
import HigherReconstruction.OddRoofDRIndexedPrimitive

/-! Primitive detection specialized to the
actual length-summed fixed target. This does not posit any square-zero
statement as an input. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open Finset DiscChart InvariantCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 570000
set_option synthInstance.maxHeartbeats 125000

section FixedPrimitive
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  (P : Palette k I) (W : ℕ)
local notation "G₀" => TargetAction.Degree P W
local notation "J" => fixed (k:=k) G₀
local notation "V" => Carrier P W
local notation "id₀" => (LinearMap.id : V →ₗ[k] V)

theorem even_primitive_zero (H : V →ₗ[k] V)
    (h : (deconcat P W).comp H =
      (TensorProduct.map H id₀ + TensorProduct.map id₀ H).comp (deconcat P W))
    (h0 : (projection P W 0).comp H = 0) (h1 : (projection P W 1).comp H = 0) :
    H=0 :=
  IndexedTensor.even_primitive_zero (k:=k) (fun n => ↥(J n)) (fixedFamily P W)
    (actualCut_injective P W) H h h0 h1

#print axioms even_primitive_zero
end FixedPrimitive
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength

