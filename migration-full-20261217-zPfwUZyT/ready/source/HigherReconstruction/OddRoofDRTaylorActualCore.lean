import HigherReconstruction.OddRoofDRTaylorCanonicalCut
import HigherReconstruction.OddRoofDRCoreInjective
import HigherReconstruction.HHBCSourceCalibration

/-! Actual unprojected length-one chain equality. This uses the literal
coefficient calibration, faithful core projection and the actual fixed
target operators. No relative-coderivation or full arity claim here. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorActualCore
open TargetAction DiscChart TaylorCanonicalCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W) (o : Weight.Labels I)
local notation "J" => SourcePair.SourceFixed k I W
local notation "K" => InvariantCut.fixed (k:=k) (TargetAction.Degree P W)

def left (n m : ℕ) : J n →ₗ[k] K m :=
  (TargetInvariant.unaryFixed P W m).comp (TaylorCanonicalCut.F T n m) +
    (TargetInvariant.binaryFixed P W m).comp (TaylorCanonicalCut.F T n (m+1))

theorem no_long (n m : ℕ) (h : n < m) : TaylorCanonicalCut.F T n m = 0 := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  rw [F_read,SourceQuotient.invariant_factorial,LinearMap.zero_apply]
  change ((Nat.factorial n:k)⁻¹) •
    Mixed.assemble T (fun _ : Fin n => 1) (fun _ => le_rfl) m z.val = 0
  rw [Mixed.no_long T (fun _ : Fin n => 1) (fun _ => le_rfl) m h,LinearMap.zero_apply,smul_zero]

theorem actual_at_least_two (hEq : T.Equation o) (hSwap : Swap T)
    (n : ℕ) (z : J (2+n)) :
    left T (2+n) 1 z = TaylorCanonicalCut.F T (1+n) 1 (SourcePair.Q₂fixed o n z) := by
  apply Subtype.ext
  apply core_injective P W
  change core
    ((TargetInvariant.unaryFixed P W 1 (TaylorCanonicalCut.F T (2+n) 1 z)).val +
     (TargetInvariant.binaryFixed P W 1 (TaylorCanonicalCut.F T (2+n) 2 z)).val) = _
  rw [map_add,TargetInvariant.unaryFixed_read, F_read,
    FixedRange.canonical_binary_core,F_read,F_read]
  exact (fixed_core_equation T o hEq hSwap z).symm

theorem actual_empty : left T 0 1 = 0 := by
  rw [left,no_long T 0 1 (by decide),no_long T 0 2 (by decide)]
  simp

theorem actual_unary (hEq : T.Equation o) (hSwap : Swap T) : left T 1 1 = 0 := by
  rw [left,no_long T 1 2 (by decide)]
  simp only [LinearMap.comp_zero,add_zero]
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  apply core_injective P W
  rw [LinearMap.comp_apply,LinearMap.zero_apply,TargetInvariant.unaryFixed_read,F_read,
    SourceQuotient.invariant_factorial]
  simp only [Nat.factorial_one,Nat.cast_one,inv_one,one_smul,FixedRange.fixed_read]
  change core (TargetUnary.targetUnary P W 1
    (Mixed.assemble T (fun _ : Fin 1 => 1) (fun _ => le_rfl) 1 z.val)) = core 0
  rw [map_zero]
  exact LinearMap.congr_fun (literal_core_unary T o hEq hSwap) z.val

#print axioms actual_at_least_two
#print axioms actual_empty
#print axioms actual_unary
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorActualCore
