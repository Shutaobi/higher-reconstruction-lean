import HigherReconstruction.HHBarKoszulSign
import HigherReconstruction.HHBarKoszulTwo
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
/-! The binary part is the suspended multiplication on *arbitrary*
integer-homogeneous dg elements, with the sign of the unshifted
Clifford crossing supplied internally by the square model. -/

open BarVariation (taylor)
variable (b : I → P k I)
theorem two_native (d : Bool) (e : p+q=n) (x : target k I d p) (y : target k I d q) :
    native b d n (taylor (operations b d) (BarTriangular.letter x.val * BarTriangular.letter y.val)) =
      koszulSign k (p-1) • Square.product (native b d p x.val) (native b d q y.val) := by
  let F (u v : Letters k (Label k I × ℤ)) :=
    native b d n (taylor (operations b d) (BarTriangular.letter u * BarTriangular.letter v))
  let G (u v : Letters k (Label k I × ℤ)) :=
    koszulSign k (p-1) • Square.product (native b d p u) (native b d q v)
  refine by_fiber x.val x.property (fun u => F u y.val = G u y.val) ?_ ?_ ?_ ?_
  · simp [F,G,Square.product]
    rfl
  · intro u v hu hv
    unfold F G at *
    rw [map_add,add_mul,map_add,map_add,map_add,Square.left_add,smul_add,hu,hv]
  · intro r u hu
    unfold F G at *
    rw [map_smul,smul_mul_assoc,map_smul,map_smul,hu,map_smul,Square.left_smul,
      smul_comm r (koszulSign k (p-1))]
  intro a ha
  refine by_fiber y.val y.property
    (fun v => F (Finsupp.single a 1) v = G (Finsupp.single a 1) v) ?_ ?_ ?_ ?_
  · simp [F,G,Square.product]
    rfl
  · intro u v hu hv
    unfold F G at *
    rw [map_add,mul_add,map_add,map_add,map_add,Square.right_add,smul_add,hu,hv]
  · intro r u hu
    unfold F G at *
    rw [map_smul,mul_smul_comm,map_smul,map_smul,hu,map_smul,Square.right_smul,
      smul_comm r (koszulSign k (p-1))]
  · intro c hc
    unfold F G
    rw [taylor_two]
    exact label_product b d e a c ha hc

theorem true_m (d : Bool) (e : p+q=n) (x : target k I d p) (y : target k I d q) :
    dg b d n ⟨_,two_mem b d e x y⟩ =
      koszulSign k (p-1) • (model b d).m e (dg b d p x) (dg b d q y) := by
  apply flat_inj b d n
  rw [map_smul,flat_mul]
  exact two_native b d e x y

theorem mul_symm (d : Bool) (e : p+q=n) (x : (model b d).c.X p) (y : (model b d).c.X q) :
    ((dg b d n).symm (koszulSign k (p-1) • (model b d).m e x y)).val =
      taylor (operations b d) (BarTriangular.letter ((dg b d p).symm x).val * BarTriangular.letter ((dg b d q).symm y).val) := by
  have eq := true_m b d e ((dg b d p).symm x) ((dg b d q).symm y)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at eq
  rw [← eq,LinearEquiv.symm_apply_apply]

#print axioms true_m
#print axioms mul_symm
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
