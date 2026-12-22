import HigherReconstruction.HHBarAtOneQuasi
import HigherReconstruction.HHBarCharCentral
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
/-! Smith's actual Π₁: reduce every entry modulo the maximal
ideal and evaluate the resulting endomorphism on 1. No projection
chosen from abstract quasi-isomorphism data. -/
namespace SmithPi
open AxisSwap
open scoped Classical
abbrev E₀ (k I : Type*) [Field k] := Ext k (I → k)
abbrev End₀ (k I : Type*) [Field k] := DiagonalOrdinary.E k I

def reduce (k I : Type*) [Field k] [Fintype I] : Plain k I →+* End₀ k I :=
  changeRing I (MvPowerSeries.constantCoeff : P k I →+* k)

theorem reduce_scale (a : k) (x : Plain k I) : reduce k I (a • x) = a • reduce k I x := by
  rw [reduce,plain_smul,change_smul,constantCoeff_C]

theorem reduce_entry (x : Plain k I) (i j : Leg I) :
    coeffs (reduce k I x) i j = constantCoeff (coeffs x i j) := change_coeffs _ _ _ _

theorem reduce_parity (x : Plain k I) : reduce k I (parity x) = parity (reduce k I x) :=
  change_parity _ _

theorem reduce_Wg (i : I) : reduce k I (Wg (P k I) i) = Wg k i := by
  rw [reduce,Wg,change_wedge,Wg]
  congr 1
  funext j
  rw [Pi.single_apply,Pi.single_apply]
  split <;> simp

theorem reduce_Ct (i : I) : reduce k I (Ct (P k I) i) = Ct k i := by
  rw [reduce,Ct,← row_single,change_contract,Ct,← row_single]
  congr 2
  funext j
  rw [Pi.single_apply,Pi.single_apply]
  split <;> simp

theorem reduce_D (hb : ∀ i, constantCoeff (b i) = 0) : reduce k I (smithD b) = 0 := by
  rw [smithD,decomp_W,decomp_C,reduce,map_neg,map_add,map_sum,map_sum]
  simp only [change_smul,constantCoeff_X,hb,zero_smul,Finset.sum_const_zero,add_zero,neg_zero]

theorem reduce_d (hb : ∀ i, constantCoeff (b i) = 0) (x : Plain k I) :
    reduce k I (differential b x) = 0 := by
  change reduce k I (smithD b * x - parity x * smithD b) = 0
  rw [map_sub,map_mul,map_mul,reduce_D hb,mul_zero,zero_mul,sub_zero]

def project (k I : Type*) [Field k] [Fintype I] [DecidableEq I] :
    Plain k I →ₗ[k] E₀ k I where
  toFun x := reduce k I x 1
  map_add' x y := by rw [map_add,LinearMap.add_apply]
  map_smul' a x := by rw [reduce_scale,LinearMap.smul_apply,RingHom.id_apply]

theorem project_boundary (hb : ∀ i, constantCoeff (b i) = 0) (x : Plain k I) :
    project k I (differential b x) = 0 := by
  change reduce k I (differential b x) 1 = 0
  rw [reduce_d hb]
  rfl

#print axioms reduce_Wg
#print axioms reduce_Ct
#print axioms project_boundary
end SmithPi
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
