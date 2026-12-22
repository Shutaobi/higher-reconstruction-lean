import HigherReconstruction.HHBarMonoBasis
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

/-! The parity multiplication is read on the actual monomial representatives.
The output is supported at Laurent exponent zero, proved using both projections.
The suspended binary law below is for arbitrary shifted inputs. -/

namespace Palette
variable (P : Palette k I)

def times (i j : P.S) : Letters k P.S := forget (P.basic.repr (i.val*j.val))

theorem product_grade (i j : P.S) :
    ∀ z ∈ (P.basic.repr (i.val*j.val)).support,
      Unfold.wt false P.g z = P.g i + P.g j + 1 := by
  intro z hz
  have e : Unfold.wt false P.g z + 1 = (P.size i:ℤ)+(P.size j:ℤ) :=
    P.evenFrame.support (n:=(P.size i:ℤ)+(P.size j:ℤ)) (x:=i.val*j.val)
      (piece_mul (P.weight i) (P.weight j)) z hz
  unfold g at *
  omega

theorem product_order (i j : P.S) (z : P.S × ℤ)
    (hz : z ∈ (P.basic.repr (i.val*j.val)).support) : P.size z.1=P.size i+P.size j := by
  let T := P.evenFrame
  have h : i.val*j.val ∈ (evenLayers k I).slice (P.size i+P.size j) :=
    exact_mul (P.order i) (P.order j)
  by_contra ne
  apply Finsupp.mem_support_iff.mp hz
  change T.e z ≠ P.size i+P.size j at ne
  change T.basis.coord z (i.val*j.val) = 0
  rw [← T.coord z, LinearMap.comp_apply, Layers.project_slice _ _ h, if_neg (Ne.symm ne), map_zero]

theorem product_zero (i j : P.S) (z : P.S × ℤ)
    (hz : z ∈ (P.basic.repr (i.val*j.val)).support) : z.2=0 := by
  have o := P.product_order i j z hz
  have m := P.product_grade i j z hz
  simp only [Unfold.wt, g, step] at m
  omega

theorem read_times (i j : P.S) :
    Unfold.move false P.g (P.g i + P.g j + 1) (P.times i j) = P.basic.repr (i.val*j.val) :=
  move_forget _ _ _ (P.product_grade i j)

theorem shift_basic (i : ℤ) (x : Exterior k I) :
    Unfold.shift i (P.basic.repr x) = P.basic.repr (period k i • x) := by
  have e : (Unfold.shift i).comp P.basic.repr.toLinearMap = P.basic.repr.toLinearMap.comp (scale k I i) := by
    apply P.basic.ext
    intro y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
      shift_single, ← P.basic.repr_self (y.1,y.2+i)]
    apply congrArg P.basic.repr
    rw [P.basic_eq, P.basic_eq]
    change period k (y.2+i) • y.1.val = period k i • period k y.2 • y.1.val
    rw [← mul_smul, periods, add_comm]
  exact LinearMap.congr_fun e x

/-- Only the two low arities in the parity model; no assumptions on the
periodic lift or on multiplicativity of the morphism are present. -/
structure Minimal (m : List P.S → Letters k P.S) : Prop where
  zero : ∀ a, m [a] = 0
  pair : ∀ i j, m [i,j] = koszulSign k (P.g i) • P.times i j

theorem to_even {m : List P.S → Letters k P.S} (hm : P.Minimal m) :
    Taylor.Minimal P.evenFrame (Unfold.lift false P.g P.g 1 m) := by
  constructor
  · intro z
    simp [Unfold.lift, hm.zero]
  · rintro ⟨a,i⟩ ⟨b,j⟩
    change Unfold.lift false P.g P.g 1 m [(a,i),(b,j)] =
      koszulSign k (Unfold.wt false P.g (a,i)) •
        P.basic.repr (P.basic (a,i) * P.basic (b,j))
    have s : koszulSign k (step false*i*(P.g b+1)) = 1 := by
      rw [step, mul_assoc, show 2*(i*(P.g b+1)) = 0+2*(i*(P.g b+1)) by omega, sign_even, sign_zero]
    rw [Unfold.binary false P.g a b i j _ (hm.pair a b), s, one_smul, P.read_times,
      P.shift_basic, P.basic_eq, P.basic_eq]
    change _ = _ • P.basic.repr ((period k i • a.val)*(period k j • b.val))
    rw [smul_mul_assoc, mul_smul_comm, ← mul_smul, periods]

end Palette
#print axioms Palette.product_zero
#print axioms Palette.to_even
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
