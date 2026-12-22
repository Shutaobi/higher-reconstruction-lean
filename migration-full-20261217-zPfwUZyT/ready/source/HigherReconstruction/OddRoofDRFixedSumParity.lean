import HigherReconstruction.OddRoofDRFixedSumBasic
import HigherReconstruction.OddRoofDRTargetParitySquare

/-! Parity involution and unary anticommutation on the actual length sum. -/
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

theorem totalParity_square : (totalParity P W).comp (totalParity P W) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  change gradeFamily P W (parityFixed G₀)
      (gradeFamily P W (parityFixed G₀) (includeLength P W n x)) = includeLength P W n x
  rw [gradeFamily_at,gradeFamily_at]
  exact congrArg (includeLength P W n) (LinearMap.congr_fun (parity_square_fixed P W n) x)

variable [CharZero k]

theorem totalUnary_anti :
    (totalUnary P W).comp (totalParity P W) = (-1:k) • ((totalParity P W).comp (totalUnary P W)) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  change gradeFamily P W (unaryFixed P W)
      (gradeFamily P W (parityFixed G₀) (includeLength P W n x)) =
    (-1:k) • (gradeFamily P W (parityFixed G₀) (gradeFamily P W (unaryFixed P W) (includeLength P W n x)))
  rw [gradeFamily_at,gradeFamily_at,gradeFamily_at,gradeFamily_at]
  have h := LinearMap.congr_fun (unary_parity_anti_fixed P W n) x
  change parityFixed G₀ n (unaryFixed P W n x) =
    (-1:k) • (unaryFixed P W n (parityFixed G₀ n x)) at h
  rw [h,map_smul,smul_smul,neg_mul_neg,one_mul,one_smul]

#print axioms totalParity_square
#print axioms totalUnary_anti
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
