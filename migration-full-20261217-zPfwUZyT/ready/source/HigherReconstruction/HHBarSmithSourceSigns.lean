import HigherReconstruction.HHBarSmithTailFormula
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

/-! Compute the parity of the w, v, a tail terms at every length.
On the exterior fibre the action is sign reversal of all generators. -/
namespace Tail
variable (T : Palette k I) {μ : List T.S → Letters k T.S}

theorem generator_sign (i : I) :
    KoszulWick.sign (Palette.down k I (theta k i)) = -Palette.down k I (theta k i) := by
  change KoszulWick.sign (extChange (LaurentEvaluateOne.evalOne k).toRingHom I
    (theta k i)) = -extChange (LaurentEvaluateOne.evalOne k).toRingHom I (theta k i)
  rw [theta,ext_generators,CliffordAlgebra.involute_ι]

theorem fibre_sign (v : List I) :
    KoszulWick.sign (Palette.down k I (wedge k v)) =
      koszulSign k (v.length:ℤ) • Palette.down k I (wedge k v) := by
  induction v with
  | nil =>
    have h : Palette.down k I 1 = 1 :=
      map_one (extChange (LaurentEvaluateOne.evalOne k).toRingHom I)
    change KoszulWick.sign (Palette.down k I 1) = koszulSign k 0 • Palette.down k I 1
    rw [h,map_one,sign_zero,one_smul]
  | cons i v ih =>
    have d (x y : Exterior k I) :
        Palette.down k I (x*y) = Palette.down k I x * Palette.down k I y :=
      map_mul (extChange (LaurentEvaluateOne.evalOne k).toRingHom I) _ _
    rw [wedge_cons,d,map_mul,generator_sign,ih,List.length_cons,
      Nat.cast_succ,← neg_sign,neg_smul,neg_mul,mul_smul_comm]

theorem input_sign (a : T.S) :
    KoszulWick.sign (Palette.down k I a.val) =
      koszulSign k (T.g a+1) • Palette.down k I a.val := by
  rw [← T.word_eq a,Palette.g,sub_add_cancel]
  exact fibre_sign _

theorem output_sign (g : Unfold.Parity T.g T.g 1 μ) (w : List T.S) :
    KoszulWick.sign (T.encode (μ w)) =
      koszulSign k (degree T.g w + 2) • T.encode (μ w) := by
  conv_lhs => rw [← Finsupp.sum_single (μ w),map_finsuppSum,map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single (μ w),map_finsuppSum]
  rw [Finsupp.sum,Finsupp.sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have e : T.g i + 1 ≡ degree T.g w + 2 [ZMOD 2] := by
    have p := g w i hi
    unfold Int.ModEq at p ⊢
    omega
  rw [T.encode_single,map_smul,input_sign,sign_congr e,smul_comm]

theorem degree_gen (v : List I) : degree T.g (v.map T.gen) = 0 := by
  induction v with
  | nil => rfl
  | cons i v h =>
    change T.g (T.gen i) + degree T.g (v.map T.gen) = 0
    rw [T.gen_degree,h,add_zero]

end Tail

#print axioms Tail.input_sign
#print axioms Tail.output_sign
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
