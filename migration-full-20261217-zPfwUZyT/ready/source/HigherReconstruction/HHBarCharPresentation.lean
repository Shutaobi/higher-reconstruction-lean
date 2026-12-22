import HigherReconstruction.HHBarCharInject
import HigherReconstruction.HHBarCharFibres

/-!
Actual differential and multiplication of the reduced algebra,
transported to homogeneous letters.  The suspended bar differential
and its square then come from the proved RawDG construction.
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


theorem add_mem {x : ordinary k I} (hx : x ∈ good k T n) :
    x ∈ LinearMap.range (decode k T) :=
  ⟨encode (k:=k) (T:=T) (n:=n) ⟨x,hx⟩,read_encode _⟩

theorem op_exists (v w : L k T) : decode k T v * decode k T w ∈ LinearMap.range (decode k T) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero,zero_mul]; exact Submodule.zero_mem _
  | add u v a b => rw [map_add,add_mul]; exact Submodule.add_mem _ a b
  | single i a =>
    induction w using Finsupp.induction_linear with
    | zero => rw [map_zero,mul_zero]; exact Submodule.zero_mem _
    | add u v a b => rw [map_add,mul_add]; exact Submodule.add_mem _ a b
    | single j r => exact add_mem (good_mul (decode_atom i a) (decode_atom j r))

def product (k : Type*) [Field k] (T : Finset I) : L k T →ₗ[k] L k T →ₗ[k] L k T where
  toFun v := {
    toFun w := (op_exists v w).choose
    map_add' w z := by
      apply injective
      rw [(op_exists v (w+z)).choose_spec,map_add,map_add,(op_exists v w).choose_spec,
        (op_exists v z).choose_spec,mul_add]
    map_smul' a w := by
      apply injective
      change decode k T (op_exists v (a • w)).choose = decode k T (a • (op_exists v w).choose)
      rw [(op_exists _ _).choose_spec,map_smul,map_smul,(op_exists _ _).choose_spec,
        coeff_smul,mul_smul_comm,coeff_smul] }
  map_add' v w := by
    apply LinearMap.ext
    intro z
    apply injective
    change decode k T (op_exists (v+w) z).choose =
      decode k T ((op_exists v z).choose + (op_exists w z).choose)
    rw [(op_exists _ _).choose_spec,map_add,map_add,(op_exists _ _).choose_spec,
      (op_exists _ _).choose_spec,add_mul]
  map_smul' a v := by
    apply LinearMap.ext
    intro w
    apply injective
    change decode k T (op_exists (a • v) w).choose = decode k T (a • (op_exists v w).choose)
    rw [(op_exists _ _).choose_spec,map_smul,map_smul,(op_exists _ _).choose_spec,
      coeff_smul,smul_mul_assoc,coeff_smul]

theorem decode_mul (v w : L k T) :
    decode k T (product k T v w) = decode k T v * decode k T w := (op_exists v w).choose_spec

def zero_twist (ad : Adapted T b) : Omission T b where
  ad := ad
  W := ⟨fun j => ad.1 _ j.property,0,Submodule.zero_mem _,degree.zero _ _ _⟩
  fixed := fun _ _ => map_zero _

variable [CharZero k] (ad : Adapted T b)
include ad in
theorem d_good (hx : x ∈ good k T n) : delta (D b) x ∈ good k T (n+1) := by
  rw [← (zero_twist ad).untwisted 0 hx]
  exact (zero_twist ad).df_good _ _ (Finset.Subset.refl _) hx

include ad in
theorem diff_exists (v : L k T) : delta (D b) (decode k T v) ∈ LinearMap.range (decode k T) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add u v a b => rw [map_add,map_add]; exact Submodule.add_mem _ a b
  | single i r => exact add_mem (d_good ad (decode_atom i r))

def deriv : Module.End k (L k T) where
  toFun v := (diff_exists ad v).choose
  map_add' v w := by
    apply injective
    rw [(diff_exists ad _).choose_spec,map_add,map_add,map_add,(diff_exists ad _).choose_spec,
      (diff_exists ad _).choose_spec]
  map_smul' a v := by
    apply injective
    change decode k T (diff_exists ad (a • v)).choose = decode k T (a • (diff_exists ad v).choose)
    rw [(diff_exists ad _).choose_spec,(decode k T).map_smul,(decode k T).map_smul,(diff_exists ad _).choose_spec,
      coeff_smul,map_smul,coeff_smul]

theorem decode_d (v : L k T) : decode k T (deriv ad v) = delta (D b) (decode k T v) :=
  (diff_exists ad v).choose_spec

def source : RawDG k (g (k:=k) (T:=T)) where
  d := deriv ad
  mul := product k T
  d_grade i j h := by
    have e : j.1 = i.1 + 1 := iff_degree.mp
      (by rw [decode_d]; exact d_good ad (decode_atom i 1)) j h
    unfold g; omega
  mul_grade i j a h := by
    have e : a.1 = i.1+j.1 := iff_degree.mp
      (by rw [decode_mul]; exact good_mul (decode_atom i 1) (decode_atom j 1)) a h
    unfold g; omega
  sq v := by
    apply injective
    rw [decode_d,decode_d,map_zero,D_eq]
    exact delta_sq _ _ _
  assoc x y z := by
    apply injective
    simp only [decode_mul,mul_assoc]
  leibniz i y := by
    apply injective
    rw [decode_d,decode_mul,delta_mul,map_add,decode_mul,decode_d,map_smul,decode_mul,decode_d,
      parity_twist i.1 _ (decode_atom i 1).1,g,sub_add_cancel]
    unfold DiagonalWeights.twist koszulSign
    split
    · rw [one_smul]
    · rw [Point.negmul,show ∀ z : ordinary k I, (-1:k) • z = -z from fun z => neg_one_smul k z]

#print axioms decode_mul
#print axioms source
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
