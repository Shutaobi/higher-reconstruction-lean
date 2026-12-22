import HigherReconstruction.HHBarCharHExtJet
import HigherReconstruction.HHBarCharHExtGenerate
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

/-- The negative wedge correction is forced by δ(factorization a v)
(factorization b w) = scalar (b v + a w). -/
def corrected (i : I) (a : I → P k I) : ordinary k I :=
  factorization (LinearMap.proj i) (-column a)

theorem corr_wt (i : I) (a : I → P k I) : wt 1 (corrected i a) :=
  factorization_pi _ _ (fun _ hx => hx i)
    (fun j => (Mono.single (a j) 1 (show 2*1=(2:ℤ) by decide)).neg)

theorem corr_d {i : I} {a : I → P k I} (h : Splits (b i) a) :
    delta (D b) (corrected i a) = 0 := by
  have e : row k I (column a) = column b i := by
    rw [row,rowAll_apply,column,← h]
    simp only [coord,column,AddMonoidAlgebra.single_mul_single,zero_add]
    exact (map_sum (AddMonoidAlgebra.singleAddHom (1 : ℤ) : P k I →+ Target k I)
      (fun j => X j * a j) Finset.univ).symm
  rw [D_eq,corrected,Car.fields,LinearMap.proj_apply,map_neg,e,add_neg_cancel]
  exact map_zero (algebraMap (Target k I) (ordinary k I))

theorem corr_reduce (i : I) {a : I → P k I} (ha : ∀ j, constantCoeff (a j) = 0) :
    small k I (corrected i a) = read (Periodic k) i := by
  have e : (fun j=> origin k I ((-column a) j)) = 0 := by
    funext j
    rw [Pi.neg_apply,map_neg,column,origin_single,ha,AddMonoidAlgebra.single_zero,neg_zero]
    rfl
  change changeRing I (origin k I) (Residual.take (Target k I) i + wedge (-column a)) = _
  rw [map_add,change_take,change_wedge,e,map_zero,add_zero]

#print axioms corr_d
#print axioms corr_reduce
end HExt
end HigherReconstruction.Characteristic.K
