import HigherReconstruction.HHBarCharHExtGrade
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

/-- The filtration is measured by actual products of contractions. -/
abbrev dual (k I : Type*) [Field k] (i : I) : Module.Dual (Periodic k) (I → Periodic k) :=
  LinearMap.proj i

def lengthAt (m : ℕ) (x : Exterior k I) : Prop :=
  reg k I x ∈ Point.E (dual k I) m

theorem total (x : Exterior k I) : lengthAt 0 x := by
  unfold lengthAt
  refine Residual.axes (fun z => reg k I z ∈ Point.E (dual k I) 0) ?_ ?_ ?_ ?_ x
  · dsimp only;rw [map_one]
    exact Point.mono_mem _ [] le_rfl
  · intro u v hu hv;rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro a u hu;rw [map_smul]; exact Submodule.smul_mem _ a hu
  · intro i u hu
    rw [show reg k I (Residual.put (Periodic k) i u) = read (Periodic k) i * reg k I u
      from letter _ _]
    exact Point.decrease _ (Nat.zero_le _) (Point.product _ (Point.mono_single _ i) hu)

theorem head_length (i : I) (u : Exterior k I) :
    read (Periodic k) i * reg k I u ∈ Point.E (dual k I) 1 := by
  have h : reg k I u ∈ Point.E (dual k I) 0 := total u
  have t := Point.product (dual k I) (Point.mono_single (dual k I) i) h
  exact t

theorem remainder (x : Exterior k I) : lengthAt 1 (x - aug x • 1) := by
  refine Residual.axes (fun z => lengthAt 1 (z-aug z • 1)) ?_ ?_ ?_ ?_ x
  · dsimp only;rw [map_one,one_smul,sub_self,lengthAt,map_zero];exact Submodule.zero_mem _
  · intro u v hu hv
    rw [map_add,add_smul,add_sub_add_comm,lengthAt,map_add]
    exact Submodule.add_mem _ hu hv
  · intro a u hu
    rw [map_smul,smul_assoc,← smul_sub,lengthAt,map_smul]
    exact Submodule.smul_mem _ a hu
  · intro i u _
    have h : aug (Residual.put (Periodic k) i u) = 0 := by
      rw [Residual.put,wedge_apply,map_mul,aug_ι,zero_mul]
    rw [h,zero_smul,sub_zero,lengthAt,
      show reg k I (Residual.put (Periodic k) i u) = read (Periodic k) i * reg k I u
        from letter _ _]
    exact head_length i u

theorem positive {x : Exterior k I} (hx : aug x = 0) : lengthAt 1 x := by
  have h := remainder x
  rwa [hx,zero_smul,sub_zero] at h

namespace lengthAt
variable {a b : ℕ} {x y : Exterior k I}
theorem mul (hx : lengthAt a x) (hy : lengthAt b y) : lengthAt (a+b) (x*y) := by
  rw [lengthAt,map_mul]
  exact Point.product _ hx hy
theorem add (hx : lengthAt a x) (hy : lengthAt a y) : lengthAt a (x+y) := by
  rw [lengthAt,map_add]
  exact Submodule.add_mem _ hx hy
theorem smul (hx : lengthAt a x) (u : Periodic k) : lengthAt a (u • x) := by
  rw [lengthAt,map_smul]
  exact Submodule.smul_mem _ u hx
theorem out (hx : lengthAt a x) (h : Fintype.card I < a) : x=0 := by
  apply show Function.Injective (reg k I) from faithful
  rw [map_zero]
  exact Point.end_filtration _ h hx
end lengthAt

theorem wedge_nil {x : Exterior k I} (h : aug x = 0) : x^(Fintype.card I+1) = 0 := by
  apply show Function.Injective (reg k I) from faithful
  rw [map_pow,map_zero]
  exact Point.nil (dual k I) (positive h) _ (by omega)

#print axioms wedge_nil
#print axioms remainder
end HExt
end HigherReconstruction.Characteristic.K
