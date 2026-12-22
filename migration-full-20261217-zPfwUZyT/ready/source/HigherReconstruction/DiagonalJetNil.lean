import HigherReconstruction.DiagonalJetOrder

/-!
# The nilpotent elements of the characteristic image in degree zero

The residue is the actual vacuum coefficient. Nilpotence is detected there
and is equivalent to having exterior order at least two in degree zero.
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

theorem vacuum_value (hu : u ∈ central k T) (hw : wt 0 u) :
    u 1 = atom (const k I u) • 1 := by
  have h := kills (Point.decrease em (show 1 ≤ 2 by decide) (even hu hw))
  rw [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,sub_eq_zero] at h
  exact h

theorem vacuum_power (hu : u ∈ central k T) (hw : wt 0 u) (n : ℕ) :
    (u^n) 1 = atom (const k I u ^ n) • 1 := by
  induction n with
  | zero => rw [pow_zero,pow_zero,atom_one,one_smul,Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ',pow_succ,Module.End.mul_apply,ih,map_smul,vacuum_value hu hw,
      smul_smul,atom_mul]

theorem const_power (hu : u ∈ central k T) (hw : wt 0 u) (n : ℕ) :
    const k I (u^n) = const k I u ^ n := by
  change aug ((u^n) 1) (0:ℤ) = _
  rw [vacuum_power hu hw,map_smul,map_one,smul_eq_mul,mul_one,atom_val]

theorem nil_const (hu : u ∈ central k T) (hw : wt 0 u) (hn : IsNilpotent u) :
    const k I u = 0 := by
  obtain ⟨n,h⟩ := hn
  by_contra ne
  exact pow_ne_zero n ne (by rw [← const_power hu hw,h,map_zero])

theorem nil_order (hu : u ∈ central k T) (hw : wt 0 u) (hn : IsNilpotent u) :
    u ∈ Ef 2 := by
  have e := even hu hw
  rwa [nil_const hu hw hn,atom_zero,zero_smul,sub_zero] at e

theorem nil_iff (hu : u ∈ central k T) (hw : wt 0 u) :
    IsNilpotent u ↔ u ∈ Ef 2 :=
  ⟨nil_order hu hw,fun h => ⟨Fintype.card T+1,Point.nil em h _ (by omega)⟩⟩

#print axioms const_power
#print axioms nil_order
#print axioms nil_iff
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
