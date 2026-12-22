import HigherReconstruction.HHBarSmithPiJet
import HigherReconstruction.HHBarSmithPiOrbit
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
/-! For a closed *arbitrary* matrix, taking the degree-one term of
its equation recovers all the graded commutation laws. Quadratic
terms of h and nonsymmetric choices of a splitting are retained. -/
namespace SmithPi
open AxisSwap
open HigherReconstruction.Characteristic.Point (negmul mulneg)

def slope (b : I → P k I) (j i : I) := coeff (bump j) (b i)

theorem tangent_z (j : I) :
    Tangent j (wedge (R:=P k I) (fun i : I => (X i : P k I))) (Wg k j) := by
  rw [decomp_W]
  have e : (∑ i, coeff (bump j) (X i : P k I) • reduce k I (Wg (P k I) i)) =
      Wg k j := by
    rw [Finset.sum_eq_single j]
    · rw [bump,coeff_index_single_self_X,one_smul,reduce_Wg]
    · intro i _ hij
      rw [bump,coeff_index_single_X,if_neg (Ne.symm hij),zero_smul]
    · simp
  rw [← e]
  exact Tangent.sum _ _ (fun i => Tangent.coeff_scale j _ (constantCoeff_X _) _)

theorem tangent_b (j : I) (hb : ∀ i, constantCoeff (b i) = 0) :
    Tangent j (contract (rowAll b)) (∑ i, slope b j i • Ct k i) := by
  rw [decomp_C]
  apply Tangent.sum
  intro i
  have e := Tangent.coeff_scale j _ (hb i) (Ct (P k I) i)
  rw [reduce_Ct] at e
  exact e

theorem tangent_D (j : I) (hb : ∀ i, constantCoeff (b i) = 0) :
    Tangent j (smithD b) (-raising (slope b) j) := ((tangent_z j).add (tangent_b j hb)).neg

theorem tangent_cycle (j : I) (hb : ∀ i, constantCoeff (b i) = 0)
    {x : Plain k I} (dx : differential b x = 0) :
    delta (raising (slope b) j) (reduce k I x) = 0 := by
  have s := tangent_D j hb
  have e := s.right x
  change smithD b * x - parity x * smithD b = 0 at dx
  rw [sub_eq_zero] at dx
  rw [dx] at e
  have eq := e.uniq (s.left (parity x))
  rw [reduce_parity,negmul,mulneg,neg_inj] at eq
  exact sub_eq_zero.mpr eq

#print axioms tangent_D
#print axioms tangent_cycle
end SmithPi
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
