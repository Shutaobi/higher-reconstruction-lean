import HigherReconstruction.HHBarMonoOdd
import HigherReconstruction.HHBarMonoEvenMul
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

/-! The signed odd coefficients use the same parity multiplication. No
choice of square root or new multiplication is made on the second frame. -/

theorem side_laurent (n j : ℤ) (x : Exterior k I) :
    side (2*j+n) x = side n (period k j • x) := by
  rcases parity_cases n with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [show 2*j+2*a=2*(a+j) by omega, side_even, side_even, ← mul_smul, periods]
  · rw [show 2*j+(2*a+1)=2*(a+j)+1 by omega, side_odd, side_odd, ← mul_smul, periods]

namespace Palette
variable (P : Palette k I)

theorem odd_translate (n : ℤ) (x : Exterior k I) :
    Unfold.shift n (Unfold.double (P.basic.repr x)) = P.odd.repr (side n x) := by
  have e : (Unfold.shift n).comp (Unfold.double.comp P.basic.repr.toLinearMap) =
      P.odd.repr.toLinearMap.comp (side n) := by
    apply P.basic.ext
    intro y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Module.Basis.repr_self, double_single, shift_single, ← P.odd.repr_self (y.1,2*y.2+n)]
    apply congrArg P.odd.repr
    rw [P.odd_eq, P.basic_eq]
    exact side_laurent n y.2 y.1.val
  exact LinearMap.congr_fun e x

theorem times_grade (i j : P.S) (z : P.S) (h : z ∈ (P.times i j).support) :
    P.g z = P.g i+P.g j+1 := by
  classical
  rw [times,Unfold.forget,Finsupp.lmapDomain_apply] at h
  obtain ⟨⟨b,l⟩,hb,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
  have e := P.product_grade i j (b,l) hb
  have e0 : l=0 := P.product_zero i j (b,l) hb
  simpa [Unfold.wt,e0] using e

theorem times_odd (i j : P.S) :
    Unfold.move true P.g (P.g i + P.g j + 1) (P.times i j) =
      Unfold.double (P.basic.repr (i.val*j.val)) := by
  rw [← P.read_times, double_move _ _ (fun b hb => by rw [P.times_grade i j b hb])]

theorem repr_sign (i : P.S) : KoszulWick.sign i.val = koszulSign k (P.g i+1) • i.val := by
  have e := sign_word (k:=k) (P.repr i)
  rw [P.word_eq] at e
  rw [g,sub_add_cancel]
  exact e

theorem to_odd {m : List P.S → Letters k P.S} (hm : P.Minimal m) :
    Taylor.Minimal P.oddFrame (Unfold.lift true P.g P.g 1 m) := by
  constructor
  · intro z; simp [Unfold.lift, hm.zero]
  · rintro ⟨a,i⟩ ⟨b,j⟩
    change Unfold.lift true P.g P.g 1 m [(a,i),(b,j)] =
      koszulSign k (Unfold.wt true P.g (a,i)) •
        P.odd.repr (P.odd (a,i) * P.odd (b,j))
    rw [Unfold.binary true P.g a b i j _ (hm.pair a b), step, one_mul, P.times_odd,
      P.odd_translate, P.odd_eq, P.odd_eq]
    change _ = _ • P.odd.repr (side i a.val * side j b.val)
    rw [side_mul _ _ _ _ _ (P.repr_sign b), map_smul]

end Palette
#print axioms Palette.times_grade
#print axioms Palette.to_odd
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
