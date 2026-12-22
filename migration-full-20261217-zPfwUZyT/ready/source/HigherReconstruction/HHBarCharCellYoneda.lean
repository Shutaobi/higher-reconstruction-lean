import HigherReconstruction.HHBarCharCellSteps

/-!
The two chosen objects are the actual right Yoneda modules over
the endomorphisms of 0. A homogeneous degree-n right-module map
on these free graded rank-one objects is left multiplication by
its value on the unit; its Hom differential is the polynomial
two-object differential. This identifies both ends, including the
genuine full matrix factorization model S=∅.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

open BarTriangular BarCoderivation BarDesuspension HHBarMap
namespace MatrixBar

open Polys
namespace Family
variable [CharZero k] (M : Omission T b) (h : S ⊆ T)
  {u v : End k I} (f : _root_.Polynomial k)
set_option maxHeartbeats 650000

open HigherReconstruction.Characteristic.Envelope (Twist Cell)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)

variable (ad : Adapted T b) (hu : u ∈ Point.E (omitted0 k T) 3) (gu : wt 1 u)
local notation "tw" => (deform ad hu gu)
local notation "X" => _root_.Polynomial.X
local notation "σ" => HigherReconstruction.Characteristic.Envelope.sign


def obj (i : Bool) : Twist (base tw h) :=
  if i then twist tw h X (cube_central hu) gu else Twist.empty (base tw h)

theorem obj_d (i : Bool) (x : k → ordinary k I) :
    (obj h ad hu gu i).diff x = (tw).polyD false i x := by
  cases i
  · rw [Twist.diff_apply,obj,if_neg (by decide)]
    change _ + (0 : k → ordinary k I)*x = _
    rw [zero_mul,add_zero]
    rfl
  · funext t
    rw [Twist.diff_apply,Pi.add_apply,Pi.mul_apply,base_d,obj,if_pos rfl,
      Omission.polyD_apply,Omission.formula,time_param false]
    change _ + sectionP X u t * x t =
      _ + parameter I t • (includeC k I u * x t) - (0 : Target k I) • _
    rw [sectionP,_root_.Polynomial.eval_X,smul_mul_assoc,zero_smul,sub_zero]

theorem obj_gr (i : Bool) (n : ℤ) :
    (obj h ad hu gu i).cell.gr n = polyGood k S n := rfl

theorem obj_thick :
    (obj h ad hu gu false).cell.Thick (obj h ad hu gu true).cell :=
  thick tw h X hu gu

theorem left_hom (i j : Bool) {x : k → ordinary k I} (hx : x ∈ polyGood k S n)
    (y : k → ordinary k I) :
    (obj h ad hu gu j).diff (x*y) =
      (tw).polyD i j x * y + σ n (x * (obj h ad hu gu i).diff y) := by
  rw [obj_d,obj_d]
  funext t
  rw [Pi.add_apply,Pi.mul_apply,Omission.polyD_apply,Omission.polyD_apply,Pi.mul_apply]
  unfold Omission.df
  rw [(tw).W.leibniz _ (parameter I (time i t)),parity_twist n _ (hx.2 t).1]
  unfold DiagonalWeights.twist HigherReconstruction.Characteristic.Envelope.sign
  split
  · rfl
  · rw [Point.negmul];rfl

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem right_coefficient {R : Type*} [Ring R] (F : R →ₗ[Rᵐᵒᵖ] R) (y : R) :
    F y = F 1 * y := by
  have e : F (1*y) = F 1 * y := map_smul F (MulOpposite.op y) (1:R)
  rwa [one_mul] at e

def leftMul (x : k → ordinary k I) :
    (k → ordinary k I) →ₗ[(k → ordinary k I)ᵐᵒᵖ] (k → ordinary k I) where
  toFun y := x*y
  map_add' := mul_add x
  map_smul' c y := (mul_assoc x y c.unop).symm

theorem hom_coefficient (i j : Bool)
    (F : (k → ordinary k I) →ₗ[(k → ordinary k I)ᵐᵒᵖ] (k → ordinary k I))
    (hf : ∀ (p : ℤ) (x : k → ordinary k I), x ∈ (obj h ad hu gu i).cell.gr p →
      F x ∈ (obj h ad hu gu j).cell.gr (n+p)) :
    ∃! x : polySpace k S n, F = leftMul x.val := by
  have hx : F 1 ∈ polyGood k S n := by
    have e := hf 0 1 (base tw h).one
    rw [add_zero] at e
    exact e
  refine ⟨⟨_,hx⟩,LinearMap.ext (right_coefficient F),?_⟩
  intro x e
  apply Subtype.ext
  change x.val = F 1
  rw [e]
  exact (mul_one _).symm

#print axioms obj_thick
#print axioms obj_d
#print axioms left_hom
#print axioms hom_coefficient
end Family
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
