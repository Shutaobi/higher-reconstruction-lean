import HigherReconstruction.OddRoofDRFixedSumParity

/-! Parity involution and anticommutation of the actual length-summed operators. -/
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

variable [CharZero k]

theorem totalBinary_anti :
    (totalBinary P W).comp (totalParity P W) = (-1:k) • ((totalParity P W).comp (totalBinary P W)) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  change totalBinary P W (gradeFamily P W (parityFixed G₀) (includeLength P W n x)) =
    (-1:k) • (gradeFamily P W (parityFixed G₀) (totalBinary P W (includeLength P W n x)))
  rw [gradeFamily_at]
  cases n with
  | zero => simp only [totalBinary_at_zero,map_zero,smul_zero]
  | succ n =>
    rw [totalBinary_at_succ,totalBinary_at_succ,gradeFamily_at]
    have h := LinearMap.congr_fun (binary_parity_anti_fixed P W n) x
    change parityFixed G₀ n (binaryFixed P W n x) =
      (-1:k) • (binaryFixed P W n (parityFixed G₀ (n+1) x)) at h
    rw [h,map_smul,smul_smul,neg_mul_neg,one_mul,one_smul]

def totalDifferential : V →ₗ[k] V := totalUnary P W + totalBinary P W

theorem totalDifferential_anti :
    (totalDifferential P W).comp (totalParity P W) =
      (-1:k) • ((totalParity P W).comp (totalDifferential P W)) := by
  rw [totalDifferential,LinearMap.add_comp,LinearMap.comp_add,totalUnary_anti,totalBinary_anti,smul_add]

theorem projection_totalDifferential (m : ℕ) :
    (projection P W m).comp (totalDifferential P W) =
      (unaryFixed P W m).comp (projection P W m) +
        (binaryFixed P W m).comp (projection P W (m+1)) := by
  rw [totalDifferential,LinearMap.comp_add,projection_totalBinary,totalUnary,projection_gradeFamily]


#print axioms totalBinary_anti
#print axioms totalDifferential_anti
#print axioms projection_totalDifferential
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
