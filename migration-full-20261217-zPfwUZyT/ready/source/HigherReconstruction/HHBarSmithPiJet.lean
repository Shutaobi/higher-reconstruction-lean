import HigherReconstruction.HHBarSmithPiBase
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
/-! First jet of a matrix whose constant term vanishes. The product
rules used below have no boundedness or homogeneity requirement. -/
namespace SmithPi
open scoped Classical
variable {j : I} {t u : Plain k I} {a c : End₀ k I}

structure Tangent (j : I) (t : Plain k I) (a : End₀ k I) : Prop where
  zero : reduce k I t = 0
  entry : ∀ r s : Leg I, coeff (bump j) (coeffs t r s) = coeffs a r s

theorem linear_product (j : I) (x y : P k I) (hx : constantCoeff x = 0) :
    coeff (bump j) (x*y) = coeff (bump j) x * constantCoeff y := by
  rw [← derivative_at_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    map_add,map_mul,map_mul,hx,zero_mul,zero_add,derivative_at_zero,mul_comm]

namespace Tangent

theorem vanishing (h : Tangent j t a) (r s : Leg I) : constantCoeff (coeffs t r s) = 0 := by
  rw [← reduce_entry,h.zero]
  simp [coeffs]

theorem uniq (h : Tangent j t a) (e : Tangent j t c) : a = c :=
  coeffs_ext fun r s => (h.entry r s).symm.trans (e.entry r s)

theorem neg (h : Tangent j t a) : Tangent j (-t) (-a) where
  zero := by rw [map_neg,h.zero,neg_zero]
  entry r s := by
    have e := h.entry r s
    simp only [coeffs,LinearMap.neg_apply,map_neg,Finsupp.neg_apply] at e ⊢
    rw [e]

theorem add (h : Tangent j t a) (e : Tangent j u c) :
    Tangent j (t+u) (a+c) where
  zero := by rw [map_add,h.zero,e.zero,zero_add]
  entry r s := by
    rw [add_entry,map_add,h.entry,e.entry]
    simp only [coeffs,LinearMap.add_apply,map_add,Finsupp.add_apply]

theorem sum (f : I → Plain k I) (g : I → End₀ k I)
    (h : ∀ i, Tangent j (f i) (g i)) : Tangent j (∑ i, f i) (∑ i, g i) := by
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact ⟨map_zero _,fun _ _ => by simp [coeffs]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

theorem coeff_scale (j : I) (x : P k I) (hx : constantCoeff x = 0) (t : Plain k I) :
    Tangent j (x • t) (coeff (bump j) x • reduce k I t) where
  zero := by rw [reduce,change_smul,hx,zero_smul]
  entry r s := by rw [coeffs_smul,coeffs_smul,reduce_entry,linear_product j _ _ hx]

theorem right (h : Tangent j t a) (u : Plain k I) :
    Tangent j (t*u) (a * reduce k I u) where
  zero := by rw [map_mul,h.zero,zero_mul]
  entry r s := by
    rw [coeffs_mul,coeffs_mul,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [linear_product j _ _ (h.vanishing r i),h.entry,reduce_entry]

theorem left (h : Tangent j t a) (u : Plain k I) :
    Tangent j (u*t) (reduce k I u * a) where
  zero := by rw [map_mul,h.zero,mul_zero]
  entry r s := by
    rw [coeffs_mul,coeffs_mul,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm,linear_product j _ _ (h.vanishing i s),h.entry,reduce_entry,mul_comm]

end Tangent
#print axioms Tangent.coeff_scale
#print axioms Tangent.left
#print axioms Tangent.right
end SmithPi
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
