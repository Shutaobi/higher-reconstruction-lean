import HigherReconstruction.OddRoofDRFixedSumSigns
import HigherReconstruction.OddRoofDRTargetJacobiFixed

/-! The literal normalized target square has zero length-zero and length-one outputs. -/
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

theorem totalDifferential_zero_output :
    (projection P W 0).comp (totalDifferential P W) = 0 := by
  rw [projection_totalDifferential,unaryFixed_zero_length,binaryFixed_zero_length,
    LinearMap.zero_comp,LinearMap.zero_comp,zero_add]

theorem mixed_fixed_primitive :
    (unaryFixed P W 1).comp (binaryFixed P W 1) +
      (binaryFixed P W 1).comp (unaryFixed P W 2) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply core_injective P W
  change core (P:=P) (W:=W) ((unaryFixed P W 1 (binaryFixed P W 1 x)).val +
    (binaryFixed P W 1 (unaryFixed P W 2 x)).val) = core (P:=P) (W:=W) 0
  rw [map_zero]
  exact fixed_core_unary_binary P W x

theorem totalDifferential_square_project (m : ℕ) :
    (projection P W m).comp ((totalDifferential P W).comp (totalDifferential P W)) =
      ((unaryFixed P W m).comp (unaryFixed P W m)).comp (projection P W m) +
        (((unaryFixed P W m).comp (binaryFixed P W m)) +
          ((binaryFixed P W m).comp (unaryFixed P W (m+1)))).comp (projection P W (m+1)) +
        ((binaryFixed P W m).comp (binaryFixed P W (m+1))).comp (projection P W (m+1+1)) := by
  let D := totalDifferential P W
  let π := projection P W
  let U := unaryFixed P W
  let B := binaryFixed P W
  have read (n : ℕ) : (π n).comp D = (U n).comp (π n) + (B n).comp (π (n+1)) :=
    projection_totalDifferential P W n
  change (π m).comp (D.comp D) =
    ((U m).comp (U m)).comp (π m) +
      (((U m).comp (B m)) + ((B m).comp (U (m+1)))).comp (π (m+1)) +
      ((B m).comp (B (m+1))).comp (π (m+1+1))
  calc
    (π m).comp (D.comp D) = ((π m).comp D).comp D := rfl
    _ = ((U m).comp (π m) + (B m).comp (π (m+1))).comp D :=
      congrArg (fun E : V →ₗ[k] J m => E.comp D) (read m)
    _ = (U m).comp ((π m).comp D) + (B m).comp ((π (m+1)).comp D) := by
      simp only [LinearMap.add_comp,LinearMap.comp_assoc]
    _ = (U m).comp ((U m).comp (π m) + (B m).comp (π (m+1))) +
        (B m).comp ((U (m+1)).comp (π (m+1)) + (B (m+1)).comp (π (m+1+1))) := by
      rw [read m,read (m+1)]
    _ = _ := by
      simp only [LinearMap.comp_add,LinearMap.add_comp,LinearMap.comp_assoc,add_assoc]

theorem totalDifferential_square_zero_output :
    (projection P W 0).comp ((totalDifferential P W).comp (totalDifferential P W)) = 0 := by
  rw [← LinearMap.comp_assoc,totalDifferential_zero_output,LinearMap.zero_comp]

theorem totalDifferential_square_one_output :
    (projection P W 1).comp ((totalDifferential P W).comp (totalDifferential P W)) = 0 := by
  have hM : (unaryFixed P W 1).comp (binaryFixed P W 1) +
      (binaryFixed P W 1).comp (unaryFixed P W (1+1)) = 0 := mixed_fixed_primitive P W
  have hB : (binaryFixed P W 1).comp (binaryFixed P W (1+1)) = 0 :=
    fixed_binary_binary P W
  simp only [totalDifferential_square_project,unary_fixed_one_square,hM,hB,
    LinearMap.zero_comp,add_zero]


#print axioms mixed_fixed_primitive
#print axioms totalDifferential_square_project
#print axioms totalDifferential_square_zero_output
#print axioms totalDifferential_square_one_output
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
