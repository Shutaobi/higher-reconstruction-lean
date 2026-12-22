import HigherReconstruction.HHBarSmithPiDerivative
import HigherReconstruction.HHBarSmithPiBoundary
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


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
/-! Testing Smith's Π₁ on the vacuum suffices to detect cohomology.
The two simultaneous vanishing tests in the induction account for
both matrix parities. -/
namespace SmithPi
variable (β : I → I → k)

theorem detected {x : End₀ k I}
    (hd : ∀ i, delta (raising β i) x = 0) (h₁ : x 1 = 0) : x = 0 := by
  have hv : parity x 1 = 0 := by
    change KoszulWick.sign (x (KoszulWick.sign 1)) = 0
    rw [map_one,h₁,map_zero]
  apply LinearMap.ext
  intro v
  suffices h : x v = 0 ∧ parity x v = 0 from h.1
  have o := orbit_all β v
  induction o with
  | start => exact ⟨h₁,hv⟩
  | add a b _ _ s t => rw [map_add,map_add,s.1,s.2,t.1,t.2,add_zero];exact ⟨rfl,rfl⟩
  | scale r a _ s => rw [map_smul,map_smul,s.1,s.2,smul_zero];exact ⟨rfl,rfl⟩
  | step i y _ ih =>
    have h := hd i
    have e := Car.flip (raising_odd β i) h
    rw [CompletedDiagonalOperators.delta_apply,sub_eq_zero] at h
    rw [CompletedDiagonalOperators.delta_apply,parity_twice,sub_eq_zero] at e
    rw [← Module.End.mul_apply x,← e,Module.End.mul_apply,ih.2,map_zero,
      ← Module.End.mul_apply (parity x),← h,Module.End.mul_apply,ih.1,map_zero]
    exact ⟨rfl,rfl⟩

theorem matrix_zero (hb : ∀ i, constantCoeff (b i) = 0) {z : Plain k I}
    (hz : differential b z = 0) (vz : project k I z = 0) : reduce k I z = 0 :=
  detected (slope b) (fun i => tangent_cycle i hb hz) vz

theorem project_exact (hb : ∀ i, constantCoeff (b i) = 0) {z : Plain k I}
    (hz : differential b z = 0) :
    project k I z = 0 ↔ ∃ y, differential b y = z := by
  constructor
  · intro v
    exact residue_exact hz (matrix_zero hb hz v)
  · rintro ⟨y,rfl⟩
    exact project_boundary hb y

#print axioms detected
#print axioms matrix_zero
#print axioms project_exact
end SmithPi
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
