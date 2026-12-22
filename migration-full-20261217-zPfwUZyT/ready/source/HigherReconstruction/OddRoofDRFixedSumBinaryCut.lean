import HigherReconstruction.OddRoofDRFixedSumBinaryBoundary
import HigherReconstruction.OddRoofDRIndexedBinaryCutGlue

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

theorem binary_local_read (l r : ℕ) (x : J ((l+r)+1)) :
    fixedFamily P W l r (binaryFixed P W (l+r) x) =
      TensorProduct.map (binaryFixed P W l) (LinearMap.id : J r →ₗ[k] J r)
        (inputCut P W ((l+r)+1) (l+1) r x) +
      TensorProduct.map (parityFixed G₀ l) (binaryFixed P W r)
        (inputCut P W ((l+r)+1) l (r+1) x) := by
  have eL : inputCut P W ((l+r)+1) (l+1) r x = splitLeftFixed P W l r x :=
    inputCut_cast_read P W (TargetCoBinary.eL l r).symm x
  have eR : inputCut P W ((l+r)+1) l (r+1) x = splitRightFixed P W l r x :=
    inputCut_cast_read P W (TargetCoBinary.eR l r).symm x
  rw [eL,eR]
  exact binaryFixed_deconcat P W (l:=l) (r:=r) x

theorem totalBinary_coLeibniz :
    (deconcat P W).comp (totalBinary P W) =
      ((TensorProduct.map (totalBinary P W) id₀ +
        TensorProduct.map (totalParity P W) (totalBinary P W)) :
          (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)).comp (deconcat P W) :=
  IndexedTensor.binary_coLeibniz_of_reads (k:=k) (fun m => ↥(J m)) (fixedFamily P W)
    (totalBinary P W) (totalParity P W) (binaryFixed P W) (parityFixed G₀)
    (totalBinary_at_zero P W) (totalBinary_at_succ P W)
    (binary_boundary_projected P W) (binary_local_read P W)

#print axioms totalBinary_coLeibniz
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
