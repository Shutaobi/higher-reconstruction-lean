import HigherReconstruction.HHBarMonoPalette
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

/-! A direct signed product computation in the actual Clifford extension.
X q^i denotes a right power, with the Laurent unit q²=u already built in. -/

def spin (j : ℤ) : Module.End k (Exterior k I) where
  toFun x := period k j • x
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _

def side (n : ℤ) : Exterior k I →ₗ[k] Clifford k I :=
  (if n%2=0 then Clifford.liftL else Clifford.liftR).comp (spin (n/2))

open Clifford

theorem side_even (j : ℤ) (x : Exterior k I) :
    side (2*j) x = pair (period k j • x) 0 := by
  rw [side, if_pos (by omega), show 2*j/2=j by omega]
  rfl

theorem side_odd (j : ℤ) (x : Exterior k I) :
    side (2*j+1) x = pair 0 (period k j • x) := by
  rw [side, if_neg (by omega), show (2*j+1)/2=j by omega]
  rfl

theorem parity_cases (n : ℤ) : (∃ j, n=2*j) ∨ (∃ j, n=2*j+1) := by
  by_cases h : n%2=0
  · exact Or.inl ⟨n/2,by omega⟩
  · exact Or.inr ⟨n/2,by omega⟩

theorem sign_word (w : List I) : KoszulWick.sign (wedge k w) =
    koszulSign k (w.length:ℤ) • wedge k w := by
  induction w with
  | nil =>
    change KoszulWick.sign (1:Exterior k I) = koszulSign k 0 • 1
    rw [map_one, sign_zero, one_smul]
  | cons i w ih =>
    rw [wedge_cons, map_mul, ih, List.length_cons, Nat.cast_succ, ← neg_sign,
      theta, CliffordAlgebra.involute_ι, neg_mul, mul_smul_comm, neg_smul]

theorem shift_product (i j : ℤ) (x y : Exterior k I) :
    (period k i • x) * (period k j • y) = period k (i+j) • (x*y) := by
  rw [smul_mul_assoc, mul_smul_comm, ← mul_smul, periods]

theorem shift_sign (i j t : ℤ) (x y : Exterior k I)
    (hy : KoszulWick.sign y = koszulSign k t • y) :
    (period k i • x) * KoszulWick.sign (period k j • y) =
    koszulSign k t • period k (i+j) • (x*y) := by
  rw [map_smul, hy, smul_comm (period k j) (koszulSign k t), mul_smul_comm, shift_product]

theorem sign_pair (j t : ℤ) : koszulSign k (2*j*t) = 1 := by
  rw [mul_assoc, show 2*(j*t) = 0+2*(j*t) by omega, sign_even, sign_zero]

theorem sign_pair_add (j t : ℤ) : koszulSign k ((2*j+1)*t) = koszulSign k t := by
  rw [add_mul, one_mul, koszulSign_add, sign_pair, one_mul]

theorem side_mul (i j t : ℤ) (x y : Exterior k I)
    (hy : KoszulWick.sign y = koszulSign k t • y) :
    side i x * side j y = koszulSign k (i*t) • side (i+j) (x*y) := by
  rcases parity_cases i with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases parity_cases j with ⟨b,rfl⟩|⟨b,rfl⟩
  · rw [side_even, side_even, ← mul_add, side_even, sign_pair, one_smul]
    apply Clifford.ext
    · rw [fst_mul, fst_pair, fst_pair, fst_pair, snd_pair, zero_mul, smul_zero, add_zero, shift_product]
    · simp [snd_mul]
  · rw [side_even, side_odd, show 2*a+(2*b+1)=2*(a+b)+1 by omega,
      side_odd, sign_pair, one_smul]
    apply Clifford.ext
    · simp [fst_mul]
    · rw [snd_mul, fst_pair, snd_pair, snd_pair, snd_pair, zero_mul, add_zero, shift_product]
  · rw [side_odd, side_even, show 2*a+1+2*b=2*(a+b)+1 by omega, side_odd, sign_pair_add]
    apply Clifford.ext
    · simp [fst_mul]
    · rw [snd_mul, fst_pair, zero_mul, zero_add, snd_pair, fst_pair, snd_smul,
        snd_pair, shift_sign _ _ _ _ _ hy]
  · rw [side_odd, side_odd, show 2*a+1+(2*b+1)=2*(1+(a+b)) by omega, side_even, sign_pair_add]
    apply Clifford.ext
    · simp only [fst_mul, fst_pair, snd_pair, fst_smul, zero_mul, zero_add, shift_sign _ _ _ _ _ hy]
      rw [smul_comm (period k 1) (koszulSign k t), ← mul_smul, periods]
    · simp [snd_mul]

#print axioms side_mul
#print axioms sign_word
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
