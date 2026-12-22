import HigherReconstruction.OddRoofDRTaylorTargetCut
import HigherReconstruction.OddRoofDRFixedPrimitive
import HigherReconstruction.HHBCSourceInterior

/-! Actual Taylor chain defect, with no arity-zero or arity-one source
binary exception hidden in its definition. The defect vanishes on the
actual singleton output. Higher outputs need the relative split identity. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorDefect
open TargetAction DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct Classical
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000
set_option maxSynthPendingDepth 12
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W) (o : Weight.Labels I)
local notation "A" => Mixed.Grade k I W 1
local notation "D" => TargetAction.Degree P W
local notation "J" => SourcePair.SourceFixed k I W
local notation "K" => InvariantCut.fixed (k:=k) D
local notation "F" => TaylorCanonicalCut.F T
local notation "L" => TaylorActualCore.left T

def right (n m : ℕ) : J n →ₗ[k] K m :=
  match n with
  | 0 => 0
  | j+1 => (F j m).comp (SourcePair.asFixed o j)

def defect (n m : ℕ) : J n →ₗ[k] K m :=
  L n m - right T o n m

theorem source_cast_F {a b : ℕ} (e : a=b) (m : ℕ) (z : J a) :
    F b m (SourcePair.castJ e z) = F a m z := by
  subst b
  rfl

theorem asFixed_contact (j m : ℕ) (z : J (j+1+1)) :
    right T o (j+1+1) m z =
      F (1+j) m (SourcePair.Q₂fixed o j (SourcePair.castJ (by omega) z)) := by
  change F (j+1) m (SourcePair.asFixed o (j+1) z) = _
  simp only [SourcePair.asFixed,LinearMap.comp_apply,LinearEquiv.coe_coe,source_cast_F]

theorem defect_core (hEq : T.Equation o) (hSwap : Swap T) :
    ∀ n, defect T o n 1 = 0 := by
  intro n
  cases n with
  | zero =>
    rw [defect,right,TaylorActualCore.actual_empty,sub_zero]
  | succ n =>
    cases n with
    | zero =>
      rw [defect,right,TaylorActualCore.actual_unary T o hEq hSwap,
        SourcePair.asFixed,LinearMap.comp_zero,sub_zero]
    | succ j =>
      apply LinearMap.ext
      intro z
      rw [defect,LinearMap.sub_apply,LinearMap.zero_apply,sub_eq_zero,asFixed_contact]
      have e : j+1+1=2+j := by omega
      have h := TaylorActualCore.actual_at_least_two T o hEq hSwap j
        (SourcePair.castJ e z)
      have hread : L (2+j) 1 (SourcePair.castJ e z) = L (j+1+1) 1 z := by
        unfold TaylorActualCore.left
        simp only [LinearMap.add_apply,LinearMap.comp_apply,source_cast_F]
      exact hread.symm.trans h

#print axioms defect_core
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorDefect
