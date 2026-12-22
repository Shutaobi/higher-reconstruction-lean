import HigherReconstruction.HHBarCharHExtLift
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

/-- The actual exterior algebra over the Laurent ring. The grading
uses contraction operators (degree +1), not the negative degree of
the wedges on the original stabilization. -/
abbrev Exterior (k I : Type*) [Field k] := Λ (Periodic k) I
abbrev reg (k I : Type*) [Field k] [Fintype I] := represent (Periodic k) I

omit [DecidableEq I] in
theorem reg_smul (a : k) (z : Exterior k I) :
    reg k I (a • z) = algebraMap k (Periodic k) a • reg k I z := by
  rw [← IsScalarTower.algebraMap_smul (Periodic k) a z,map_smul]

def piece (k I : Type*) [Field k] [Fintype I] (n : ℤ) : Submodule k (Exterior k I) where
  carrier := {z | wt n (reg k I z)}
  zero_mem' := by change wt n (reg k I 0);rw [map_zero];exact degree.zero _ _ _
  add_mem' := by
    intro x y hx hy
    change wt n (reg k I (x+y))
    rw [map_add]
    exact degree.add hx hy
  smul_mem' := by
    intro a z hz
    change wt n (reg k I (a • z))
    rw [reg_smul]
    have ha : Mono 0 (algebraMap k (Periodic k) a) := Mono.single a 0 (by decide)
    simpa only [zero_add] using degree.scalar ha (show wt n (reg k I z) from hz)

theorem piece_mul {x y : Exterior k I} (hx : x ∈ piece k I p) (hy : y ∈ piece k I q) :
    x*y ∈ piece k I (p+q) := by
  change wt (p+q) (reg k I (x*y))
  rw [map_mul]
  exact degree.mul hx hy

theorem piece_laurent {a : Periodic k} (ha : Mono n a) :
    algebraMap (Periodic k) (Exterior k I) a ∈ piece k I n := by
  change wt n (reg k I _)
  rw [AlgHom.commutes]
  exact scalar_wt ha

theorem piece_one : (1 : Exterior k I) ∈ piece k I 0 := by
  have e : Mono 0 (1 : Periodic k) := Mono.single 1 0 (by decide)
  simpa only [map_one] using (piece_laurent (I:=I) e)

def theta (k : Type*) [Field k] (i : I) : Exterior k I :=
  ExteriorAlgebra.ι (Periodic k) (Pi.single i 1 : I → Periodic k)

theorem reg_theta (i : I) : reg k I (theta k i) = read (Periodic k) i := by
  have e := letter (R:=Periodic k) i 1
  rwa [make,Residual.put,wedge_apply,mul_one,map_one,mul_one] at e

theorem theta_one (i : I) : theta k i ∈ piece k I 1 := by
  change wt 1 (reg k I (theta k i))
  rw [reg_theta]
  exact c_wt _

theorem piece_scalar {a : Periodic k} :
    algebraMap (Periodic k) (Exterior k I) a ∈ piece k I n ↔ Mono n a := by
  refine ⟨fun h => ?_,piece_laurent⟩
  change wt n (reg k I _) at h
  rw [AlgHom.commutes] at h
  exact scalar_weight _ h

#print axioms piece_mul
#print axioms theta_one
#print axioms piece_scalar
end HExt
end HigherReconstruction.Characteristic.K
