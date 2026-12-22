import HigherReconstruction.OddRoofDRFixedSumUnaryCut
import HigherReconstruction.OddRoofDRFixedSumBinaryCut
import HigherReconstruction.OddRoofDRFixedSumOperators
import HigherReconstruction.OddRoofDRTargetEvenPrimitive
import HigherReconstruction.OddRoofDRSignedTensorSquare

/-! Global finite-support square follows from literally verified cuts and primitive detection. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open Finset DiscChart InvariantCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 130000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (P : Palette k I) (W : ℕ)
local notation "G₀" => TargetAction.Degree P W
local notation "J" => fixed (k:=k) G₀
local notation "V" => Carrier P W

local notation "id₀" => (LinearMap.id : V →ₗ[k] V)
variable [CharZero k]

theorem totalDifferential_coLeibniz :
    (deconcat P W).comp (totalDifferential P W) =
      ((TensorProduct.map (totalDifferential P W) id₀ +
        TensorProduct.map (totalParity P W) (totalDifferential P W)) :
          (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)).comp (deconcat P W) := by
  rw [totalDifferential,LinearMap.comp_add,totalUnary_coLeibniz,totalBinary_coLeibniz,
    ← LinearMap.add_comp,TensorProduct.map_add_left,TensorProduct.map_add_right,
    add_add_add_comm]

theorem totalDifferential_square_zero :
    (totalDifferential P W).comp (totalDifferential P W) = 0 := by
  refine even_primitive_zero P W _ ?_ (totalDifferential_square_zero_output P W)
    (totalDifferential_square_one_output P W)
  exact even_square_coLeibniz (deconcat P W) (totalDifferential P W) (totalParity P W)
    (totalParity_square P W) (totalDifferential_anti P W) (totalDifferential_coLeibniz P W)

theorem unary_square_all_fixed (m : ℕ) : (unaryFixed P W m).comp (unaryFixed P W m) = 0 := by
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun (totalDifferential_square_project P W m) (includeLength P W m x)
  rw [totalDifferential_square_zero,LinearMap.comp_zero,LinearMap.zero_apply] at h
  simp only [LinearMap.add_apply,LinearMap.comp_apply,projection_include_same,
    projection_include_other P W (show m ≠ m+1 by omega),
    projection_include_other P W (show m ≠ m+1+1 by omega),map_zero,add_zero] at h
  exact h.symm

theorem mixed_square_all_fixed (m : ℕ) :
    (unaryFixed P W m).comp (binaryFixed P W m) +
      (binaryFixed P W m).comp (unaryFixed P W (m+1)) = 0 := by
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun (totalDifferential_square_project P W m) (includeLength P W (m+1) x)
  rw [totalDifferential_square_zero,LinearMap.comp_zero,LinearMap.zero_apply] at h
  simp only [LinearMap.add_apply,LinearMap.comp_apply,projection_include_same,
    projection_include_other P W (show m+1 ≠ m by omega),
    projection_include_other P W (show m+1 ≠ m+1+1 by omega),map_zero,zero_add,add_zero] at h
  exact h.symm

theorem binary_square_all_fixed (m : ℕ) :
    (binaryFixed P W m).comp (binaryFixed P W (m+1)) = 0 := by
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun (totalDifferential_square_project P W m) (includeLength P W (m+1+1) x)
  rw [totalDifferential_square_zero,LinearMap.comp_zero,LinearMap.zero_apply] at h
  simp only [LinearMap.add_apply,LinearMap.comp_apply,projection_include_same,
    projection_include_other P W (show m+1+1 ≠ m by omega),
    projection_include_other P W (show m+1+1 ≠ m+1 by omega),map_zero,zero_add] at h
  exact h.symm


#print axioms totalDifferential_coLeibniz
#print axioms totalDifferential_square_zero
#print axioms unary_square_all_fixed
#print axioms mixed_square_all_fixed
#print axioms binary_square_all_fixed
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
