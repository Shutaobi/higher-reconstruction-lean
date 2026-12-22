import HigherReconstruction.HHBarCharLayerWord

/-! # Exterior order, zero exterior term and the vacuum on primitive matrices -/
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
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial
namespace FirstJet
variable {m n : ℕ} {s : ℤ} {u v : End k I}
local notation "Ef" => Point.E (omitted0 k T)
local notation "em" => omitted0 k T

omit [Fintype I] [DecidableEq I] in
theorem central_mem (hu : u ∈ central k T) : u ∈ Ef 0 := by
  unfold central at hu
  induction hu using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨j,hj,rfl⟩ := h
    exact Point.decrease em (Nat.zero_le _) (Point.mono_single em ⟨j,hj⟩)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Point.mono_mem em [] le_rfl)
  | add _ _ _ _ h g => exact Submodule.add_mem _ h g
  | mul _ _ _ _ h g =>
    have p := Point.product em (m:=0) (n:=0) h g
    rw [Nat.add_zero] at p
    exact p

omit [Fintype I] [DecidableEq I] in
theorem central_iff : u ∈ central k T ↔ u ∈ Ef 0 :=
  ⟨central_mem,cube_central⟩

def vac (k I : Type*) [Field k] : End k I →ₗ[Periodic k] Periodic k where
  toFun x := aug (x 1)
  map_add' x y := map_add aug (x 1) (y 1)
  map_smul' c x := by rw [LinearMap.smul_apply,map_smul]; rfl

def const (k I : Type*) [Field k] : End k I →+ k :=
  (Finsupp.lapply 0 : (ℤ →₀ k) →ₗ[k] k).toAddMonoidHom.comp (vac k I).toAddMonoidHom

omit [Fintype I] [DecidableEq I] in
theorem vac_one : vac k I 1 = 1 := by
  change aug ((1 : End k I) 1) = _
  rw [Module.End.one_apply,map_one]

omit [Fintype I] [DecidableEq I] in
theorem mono_kills (w : List T) (hw : 1 ≤ w.length) :
    Point.mono em w 1 = 0 := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    rw [Point.mono_cons,Module.End.mul_apply]
    by_cases h : 1 ≤ w.length
    · rw [ih h,map_zero]
    rw [show w = [] from List.length_eq_zero_iff.mp (by omega),Point.mono_nil,
      Module.End.one_apply,CliffordAlgebra.contractLeft_one]

omit [Fintype I] [DecidableEq I] in
theorem kills (hu : u ∈ Ef 1) : u 1 = 0 := by
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,hw,rfl⟩ := h
    exact mono_kills w hw
  | zero => rfl
  | add _ _ _ _ x y => rw [LinearMap.add_apply,x,y,zero_add]
  | smul _ _ _ h => rw [LinearMap.smul_apply,h,smul_zero]

omit [Fintype I] [DecidableEq I] in
theorem const_zero (hu : u ∈ Ef 1) : const k I u = 0 := by
  change aug (u 1) (0:ℤ) = _
  rw [kills hu,map_zero aug]
  rfl

#print axioms central_iff
#print axioms kills
#print axioms const_zero
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
