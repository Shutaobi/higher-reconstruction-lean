import HigherReconstruction.HHBarMonoBasis
import HigherReconstruction.HHBarMonoSkew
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

/-! Actual q^j-basis of the rank-two Clifford extension, reindexed by the
same monomial labels and a single signed integer exponent. -/

def split (A : Type*) : ((A × ℤ) ⊕ (A × ℤ)) ≃ A × ℤ where
  toFun := Sum.elim (fun x => (x.1,2*x.2)) (fun x => (x.1,2*x.2+1))
  invFun x := if x.2 % 2 = 0 then Sum.inl (x.1,x.2/2) else Sum.inr (x.1,x.2/2)
  left_inv := by
    rintro (⟨a,i⟩ | ⟨a,i⟩)
    · simp only [Sum.elim_inl, if_pos (show (2*i)%2=0 by omega), show 2*i/2=i by omega]
    · simp only [Sum.elim_inr, if_neg (show (2*i+1)%2≠0 by omega), show (2*i+1)/2=i by omega]
  right_inv := by
    rintro ⟨a,i⟩
    change Sum.elim _ _ (if i%2=0 then Sum.inl (a,i/2) else Sum.inr (a,i/2)) = _
    split
    · simp only [Sum.elim_inl,show 2*(i/2)=i by omega]
    · simp only [Sum.elim_inr,show 2*(i/2)+1=i by omega]

namespace Palette
variable (P : Palette k I)

def odd : Module.Basis (P.S × ℤ) k (Clifford k I) :=
  (P.basic.prod P.basic).reindex (split P.S)

theorem odd_eq (x : P.S × ℤ) : P.odd x = side x.2 x.1.val := by
  change ((P.basic.prod P.basic).reindex (split P.S)) x = (side x.2 x.1.val).asPair
  rw [Module.Basis.reindex_apply, Module.Basis.prod_apply]
  obtain ⟨a,i⟩ := x
  change Sum.elim _ _ (if i%2=0 then Sum.inl (a,i/2) else Sum.inr (a,i/2)) = (side i a.val).asPair
  rw [side, LinearMap.comp_apply]
  split
  · rw [Sum.elim_inl, Function.comp_apply, P.basic_eq]
    rfl
  · rw [Sum.elim_inr, Function.comp_apply, P.basic_eq]
    rfl

theorem odd_order (x : P.S × ℤ) : P.odd x ∈ exactC k I (P.size x.1) := by
  rw [P.odd_eq,side,LinearMap.comp_apply]
  split
  · exact ⟨over _ (P.order x.1),Submodule.zero_mem _⟩
  · exact ⟨Submodule.zero_mem _,over _ (P.order x.1)⟩

theorem odd_degree (x : P.S × ℤ) :
    P.odd x ∈ Clifford.grade k I (Unfold.wt true P.g x+1) := by
  rw [P.odd_eq]
  obtain ⟨a,i⟩ := x
  change side i a.val ∈ Clifford.grade k I (P.g a+1*i+1)
  rw [g]
  rcases parity_cases i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [side_even, show (P.size a:ℤ)-1+1*(2*j)+1 = 2*j + (P.size a:ℤ) by omega]
    exact ⟨shift_piece j (P.weight a),Submodule.zero_mem _⟩
  · rw [side_odd]
    refine ⟨Submodule.zero_mem _,?_⟩
    change period k j • a.val ∈ piece k I ((P.size a:ℤ)-1+1*(2*j+1)+1-1)
    rw [show (P.size a:ℤ)-1+1*(2*j+1)+1-1=2*j+(P.size a:ℤ) by omega]
    exact shift_piece j (P.weight a)

def oddFrame : Frame (oddWeights k I) where
  B := P.S × ℤ
  basis := P.odd
  e x := P.size x.1
  g := Unfold.wt true P.g
  order := P.odd_order
  degree := P.odd_degree
  u := (P.u,0)
  one := by
    rw [P.odd_eq]
    change side (2*0) P.u.val = _
    rw [side_even, show period k 0=1 from rfl, one_smul]
    rfl

end Palette
#print axioms Palette.oddFrame
#print axioms Palette.odd_eq
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
