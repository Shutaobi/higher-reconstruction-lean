import HigherReconstruction.HHBarSmithPiDetect
import HigherReconstruction.HHBarSmithPiQuotient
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
/-! Smith Prop. 3.9's two-out-of-three argument on the actual
formal matrices. Bijectivity on cohomology of both arrows follows
from bijectivity of the projected leading map on the vacuum. -/
namespace SmithPi
variable {A : Type*} {h : A → ℤ} {m : List A → Letters k A}

theorem square_zero (b : I → P k I) (x : Plain k I) :
    differential b (differential b x) = 0 := by
  let h := ∑ i, (X i : P k I) * b i
  have e : Splits h b := rfl
  exact delta_square_of_scalar _ x h (smithD_odd b) (smithD_square e)

theorem projection_inj (hb : ∀ i, constantCoeff (b i) = 0) :
    Function.Injective (projection (differential b) (project k I) (project_boundary hb)) :=
  projection_injective _ _ _ (fun _ z => (project_exact hb z).mp)

theorem triangle (hb : ∀ i, constantCoeff (b i) = 0)
    (u : Direct b h m) (z : ∀ a, m [a] = 0)
    (bij : Function.Bijective ((project k I).comp (firstMatrix u.F))) :
    Function.Bijective (onClasses (differential b) (firstMatrix u.F) (u.chain z)) ∧
    Function.Bijective (projection (differential b) (project k I) (project_boundary hb)) :=
  comparison _ _ _ _ (fun _ y => (project_exact hb y).mp) _ bij

theorem asQuasi (u : Direct b h m) (z : ∀ a, m [a] = 0)
    (bij : Function.Bijective (onClasses (differential b) (firstMatrix u.F) (u.chain z))) :
    MatrixQuasi b u.F := by
  obtain ⟨r,c⟩ := quasi _ _ _ bij
  exact ⟨u.chain z,r,c⟩

def ofTriangle (hb : ∀ i, constantCoeff (b i) = 0)
    (u : Direct b h m) (z : ∀ a, m [a] = 0)
    (bij : Function.Bijective ((project k I).comp (firstMatrix u.F))) :
    ToKoszul b h m :=
  ⟨u,asQuasi u z (triangle hb u z bij).1⟩

#print axioms square_zero
#print axioms projection_inj
#print axioms triangle
#print axioms asQuasi
#print axioms ofTriangle
end SmithPi
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
