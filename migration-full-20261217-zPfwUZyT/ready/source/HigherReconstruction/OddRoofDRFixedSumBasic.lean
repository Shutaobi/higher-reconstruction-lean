import HigherReconstruction.OddRoofDRFixedSumCut

/-! Actual finite-support length inclusions and unary, binary, and parity lifts of the checked V52/V58C carrier. -/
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

def includeLength (n : ℕ) : J n →ₗ[k] V :=
  DirectSum.lof k ℕ (fun m => ↥(J m)) n

theorem projection_include_same (n : ℕ) (x : J n) :
    projection P W n (includeLength P W n x) = x :=
  DirectSum.component.lof_self k _ _

theorem projection_include_other {n m : ℕ} (hne : n ≠ m) (x : J n) :
    projection P W m (includeLength P W n x) = 0 := by
  rw [projection,includeLength,DirectSum.component.of,dif_neg hne]

def gradeFamily (F : ∀ n, J n →ₗ[k] J n) : V →ₗ[k] V :=
  DirectSum.toModule k ℕ V (fun n => (includeLength P W n).comp (F n))

theorem gradeFamily_at (F : ∀ n, J n →ₗ[k] J n) {n : ℕ} (x : J n) :
    gradeFamily P W F (includeLength P W n x) = includeLength P W n (F n x) := by
  rw [gradeFamily,includeLength,DirectSum.toModule_lof,LinearMap.comp_apply]
  rfl

theorem projection_gradeFamily (F : ∀ n, J n →ₗ[k] J n) (m : ℕ) :
    (projection P W m).comp (gradeFamily P W F) = (F m).comp (projection P W m) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  change projection P W m (gradeFamily P W F (includeLength P W n x)) =
    F m (projection P W m (includeLength P W n x))
  rw [gradeFamily_at]
  by_cases h : n=m
  · subst n
    rw [projection_include_same,projection_include_same]
  · rw [projection_include_other P W h,projection_include_other P W h,map_zero]

def totalParity : V →ₗ[k] V := gradeFamily P W (parityFixed G₀)

theorem pairProjection_deconcat_include (n l r : ℕ) (x : J n) :
    pairProjection P W l r (deconcat P W (includeLength P W n x)) =
      inputCut P W n l r x :=
  deconcat_on_length P W n l r x

variable [CharZero k]

def totalUnary : V →ₗ[k] V := gradeFamily P W (unaryFixed P W)

def binaryBranch : (n : ℕ) → J n →ₗ[k] V
  | 0 => 0
  | n+1 => (includeLength P W n).comp (binaryFixed P W n)

def totalBinary : V →ₗ[k] V := DirectSum.toModule k ℕ V (binaryBranch P W)

theorem totalBinary_at_zero (x : J 0) : totalBinary P W (includeLength P W 0 x) = 0 := by
  rw [totalBinary,includeLength,DirectSum.toModule_lof,binaryBranch,LinearMap.zero_apply]

theorem totalBinary_at_succ (n : ℕ) (x : J (n+1)) :
    totalBinary P W (includeLength P W (n+1) x) = includeLength P W n (binaryFixed P W n x) := by
  rw [totalBinary,includeLength,DirectSum.toModule_lof,binaryBranch,LinearMap.comp_apply]

theorem projection_totalBinary (m : ℕ) :
    (projection P W m).comp (totalBinary P W) =
      (binaryFixed P W m).comp (projection P W (m+1)) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  change projection P W m (totalBinary P W (includeLength P W n x)) =
    binaryFixed P W m (projection P W (m+1) (includeLength P W n x))
  cases n with
  | zero =>
    rw [totalBinary_at_zero,map_zero,projection_include_other P W (show 0 ≠ m+1 by omega),map_zero]
  | succ n =>
    rw [totalBinary_at_succ]
    by_cases h : n=m
    · subst n
      rw [projection_include_same,projection_include_same]
    · rw [projection_include_other P W h,projection_include_other P W (show n+1 ≠ m+1 by omega),map_zero]

theorem totalUnary_at (n : ℕ) (x : J n) :
    totalUnary P W (includeLength P W n x) = includeLength P W n (unaryFixed P W n x) :=
  gradeFamily_at P W (unaryFixed P W) x

#print axioms projection_gradeFamily
#print axioms pairProjection_deconcat_include
#print axioms projection_totalBinary
#print axioms totalUnary_at
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
