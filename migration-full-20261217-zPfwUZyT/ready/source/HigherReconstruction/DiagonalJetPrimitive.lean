import HigherReconstruction.DiagonalJetTwist
import HigherReconstruction.DiagonalJetIntegral

/-!
# Cubic primitive and all-direction detection from the Euler identity
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial
namespace FirstJet
variable {m n : ℕ} {s : ℤ} {u v : End k I}
local notation "Ef" => Point.E (omitted0 k T)
local notation "em" => omitted0 k T

theorem atom_nat (k : Type*) [Field k] (m : ℕ) : atom (m:k) = (m : Periodic k) := by
  induction m with
  | zero => rw [Nat.cast_zero,Nat.cast_zero,atom_zero]
  | succ m ih => rw [Nat.cast_succ,Nat.cast_succ,atom_add,ih,atom_one]

variable [CharZero k]

omit [Fintype I] [DecidableEq I] in
theorem divide_nat (h : 0 < m) (u : End k I) :
    atom ((m:k)⁻¹) • (m • u) = u := by
  rw [← Nat.cast_smul_eq_nsmul (Periodic k),← atom_nat k,smul_smul,← atom_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h.ne'),atom_one,one_smul]

omit [Fintype I] in
theorem detect (h : u ∈ Ef m) (hm : 0 < m) (t : ∀ i : T, del k i u ∈ Ef m) :
    u ∈ Ef (m+1) := by
  have e : eu k T u ∈ Ef (m+1) := numerator_mem (v:=fun i => del k i u) t
  have a := Submodule.sub_mem _ e (euler_mod h)
  rw [sub_sub_cancel] at a
  have b := Submodule.smul_mem _ (atom ((m:k)⁻¹)) a
  rwa [divide_nat hm] at b

omit [Fintype I] in
theorem integral_gradient {v : T → End k I} (h : ∀ i, v i ∈ Ef m)
    (compat : ∀ i j, del k j (v i) + del k i (v j) ∈ Ef m) (j : T) :
    del k j (atom (((m+1:ℕ):k)⁻¹) • numerator v) - v j ∈ Ef (m+1) := by
  have a := Submodule.smul_mem _ (atom (((m+1:ℕ):k)⁻¹)) (integral_mod h compat j)
  rw [smul_sub,divide_nat (Nat.succ_pos m)] at a
  rwa [map_smul]

omit [CharZero k] [DecidableEq I] in
theorem weight_atom (t : k) (h : wt 1 u) : wt 1 (atom t • u) :=
  degree.scalar (DiagonalWeights.Mono.single t 0 (show 2*(0:ℤ)=0 by decide)) h

theorem solve (hm : 2 ≤ m) {v : T → End k I} (h : ∀ i, v i ∈ Ef m)
    (hw : ∀ i, wt 0 (v i)) (compat : ∀ i j, del k j (v i) + del k i (v j) ∈ Ef m) :
    ∃ W : Potential k T, W.op ∈ Ef (m+1) ∧ ∀ j : T, del k j W.op - v j ∈ Ef (m+1) := by
  let a := atom (((m+1:ℕ):k)⁻¹)
  have t := Submodule.smul_mem _ a (numerator_mem h)
  exact ⟨⟨a • numerator v,Point.decrease em (by omega) t,weight_atom _ (numerator_weight hw)⟩,
    t,integral_gradient h compat⟩

#print axioms divide_nat
#print axioms detect
#print axioms integral_gradient
#print axioms solve
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
