import HigherReconstruction.HHBarSmithPotential
import HigherReconstruction.HHBarMonoPeriod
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

/-! The v₁,…,vₙ of the disc are the actual exterior generators, expressed
in the chosen palette by removing only the (proved zero) period exponents. -/

namespace Palette
variable (T : Palette k I)

def axis (i : I) : Letters k T.S := Unfold.forget (T.basic.repr (theta k i))

theorem axis_order (i : I) (z : T.S × ℤ) (hz : z ∈ (T.basic.repr (theta k i)).support) :
    T.size z.1 = 1 := by
  let S := T.evenFrame
  have h : theta k i ∈ (evenLayers k I).slice 1 := letter_exact i
  by_contra ne
  apply Finsupp.mem_support_iff.mp hz
  change S.e z ≠ 1 at ne
  change S.basis.coord z (theta k i) = 0
  rw [← S.coord z, LinearMap.comp_apply, Layers.project_slice _ _ h, if_neg (Ne.symm ne), map_zero]

theorem axis_grade (i : I) (z : T.S × ℤ) (hz : z ∈ (T.basic.repr (theta k i)).support) :
    Unfold.wt false T.g z = 0 := by
  have e : Unfold.wt false T.g z + 1 = 1 :=
    T.evenFrame.support (n:=1) (x:=theta k i) (theta_one i) z hz
  omega

theorem axis_exponent (i : I) (z : T.S × ℤ) (hz : z ∈ (T.basic.repr (theta k i)).support) :
    z.2 = 0 := by
  have e := T.axis_grade i z hz
  simp only [Unfold.wt,step,g,T.axis_order i z hz] at e
  omega

theorem axis_read (i : I) :
    T.basic.repr.symm (Unfold.move false T.g 0 (T.axis i)) = theta k i := by
  rw [axis,move_forget _ _ _ (T.axis_grade i),LinearEquiv.symm_apply_apply]

theorem axis_sign (i : I) (b : T.S) (hb : b ∈ (T.axis i).support) : T.g b = 0 := by
  classical
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb)
  simp only [g,T.axis_order i z hz,Nat.cast_one,sub_self]

/-- The potential assertion includes every output component. -/
def Potential (m : List T.S → Letters k T.S) (h : MvPowerSeries I k) : Prop :=
  Smith.disc m T.axis T.u = h ∧ ∀ b ≠ T.u, Smith.disc m T.axis b = 0

theorem opposite_disc (m : List T.S → Letters k T.S) (h : MvPowerSeries I k) :
    T.Potential (Smith.adjust T.g m) h ↔ T.Potential m (-h) := by
  simp only [Potential,Smith.adjustment T.g m T.axis_sign,neg_eq_iff_eq_neg,neg_zero]

/-- Smith (3) with the suspended degree of the right input increased by one. -/
structure RightMinimal (m : List T.S → Letters k T.S) : Prop where
  zero : ∀ a, m [a] = 0
  pair : ∀ i j, koszulSign k (T.g j+1) • m [i,j] = T.times i j

theorem right_minimal (m : List T.S → Letters k T.S) :
    T.RightMinimal (Smith.adjust T.g m) ↔ T.Minimal m := by
  constructor
  · intro h
    constructor
    · intro i
      rw [← Smith.unary_adjust T.g m i,h.zero,smul_zero]
    · intro i j
      have e := h.pair i j
      rw [Smith.binary_adjust] at e
      rw [← e,sign_smul_involutive]
  · intro h
    constructor
    · intro i
      rw [Smith.adjust,h.zero,smul_zero]
    · intro i j
      rw [Smith.binary_adjust,h.pair,sign_smul_involutive]

end Palette

#print axioms Palette.axis_exponent
#print axioms Palette.axis_read
#print axioms Palette.opposite_disc
#print axioms Palette.right_minimal
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
