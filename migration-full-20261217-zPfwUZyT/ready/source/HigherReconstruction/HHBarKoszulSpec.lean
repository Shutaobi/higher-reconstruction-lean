import HigherReconstruction.HHBarAngularRoute
import HigherReconstruction.HHBarKoszulMinimal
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

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-! The geometric chart now yields actual quasi-isomorphisms to the
Koszul model. h and b are coupled by the splitting equation; all
minimal-model data before composition are still local at that chart. -/
namespace Graph.Angular.Spec
universe z z'
variable {K : Type z} [Field K] {b : I → MvPowerSeries I k}
  (X : Spec k I K)

structure AtKoszul (b : I → MvPowerSeries I k) where
  split : Splits X.h b
  map : KoszulModel.SmithMap b X.S.g X.r

variable (s : X.Square) (c : X.Classify) (U : X.AtKoszul b)

def targetMinimal (d : Bool) :
    KoszulModel.Minimal b d (Unfold.wt d X.S.g) (X.rolled d) where
  vanishes x := by
    have v := (X.point s c).rmin.zero x.1
    change Smith.adjust X.S.g X.r [x.1] = 0 at v
    simp [rolled,Unfold.lift,v]
  form := (Smith.adjusted X.grade).form d
  squares := ((X.point s c).squares d).2
  arrow := U.map.rolled X.grade d

def quantumMinimal (d : Bool) :
    KoszulModel.Minimal b d (Unfold.wt d X.T.g) (X.unfolded d) where
  vanishes x := by
    have v := (X.point s c).mmin.zero x.1
    change X.m [x.1] = 0 at v
    simp [unfolded,Unfold.lift,v]
  form := (X.point s c).mg.form d
  squares := ((X.point s c).squares d).1
  arrow := (X.targetMinimal s c U d).arrow.compose ((X.point s c).localRoute d)

theorem quantum_map (d : Bool) :
    let M := X.point s c
    let V := X.quantumMinimal s c U d
    let R := X.targetMinimal s c U d
    expand V.arrow.f = (expand R.arrow.f).comp (expand (M.arrow d)) ∧
    ∀ n z, V.cohomology n z = cls (HExt.model b d).c n (V.arrow.cycle n z) :=
  ⟨KoszulModel.Arrow.compose_chain _ _,fun _ _ => rfl⟩

end Graph.Angular.Spec
#print axioms Graph.Angular.Spec.targetMinimal
#print axioms Graph.Angular.Spec.quantumMinimal
#print axioms Graph.Angular.Spec.quantum_map
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
