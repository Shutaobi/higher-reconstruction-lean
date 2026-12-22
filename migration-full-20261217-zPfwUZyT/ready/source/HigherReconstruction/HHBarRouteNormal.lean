import HigherReconstruction.HHBarRouteScalar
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

/-! Both conjugations reach the actual normalized bar boundary. Even the
inverse scalar changes are read from the conjugated coefficients themselves.
No covariance of quantization under the resulting coordinate change is used. -/

namespace Node
open Taylor
variable [Fintype J] [DecidableEq J] (M : Node k I) (N : Node k J)

theorem normalize_even (E : M.Middle N false) :
    let A := M.evenInput N E
    let L := A.even.toStrict
    let T := M.src.evenFrame
    let S := N.src.evenFrame
    let f := adjusted T S (M.cmp N E) L
    let t := Taylor.transfer (Taylor.linear T S L) (N.quant false)
    let d := M.coeff N E 1
    d ≠ 0 ∧ IsNilpotent (A.f₁.e (U k I) - d • U k J) ∧
    L.e.symm (U k J) = d⁻¹ • U k I ∧
    (∀ v, L.e.symm (sectionOne v) = sectionOne ((evenGL L).symm v)) ∧
    Taylor.Input T T f (M.quant false) t ∧
    (insertionBar T.g t).comp (insertionBar T.g t) = 0 ∧ Function.Bijective (expand f) ∧
    (∀ i j, f [i] j - (Finsupp.single i (1:k)) j ≠ 0 → T.e i < T.e j) := by
  dsimp only
  rw [M.even_scalar N E]
  rw [← Units.val_inv_eq_inv_val]
  have A := M.evenInput N E
  obtain ⟨_,h,p,r,a,b,_,c,_⟩ := A.even_bar
  exact ⟨Units.ne_zero _,h,r,p,a,transfer_sq M.src.evenFrame N.src.evenFrame
    A.even.toStrict (N.squares false).1,b,c⟩

open Clifford

theorem normalize_odd (E : M.Middle N true) :
    let A := M.oddInput N E
    let L := A.odd.toStrict
    let T := M.src.oddFrame
    let S := N.src.oddFrame
    let f := adjusted T S (M.cmp N E) L
    let t := Taylor.transfer (Taylor.linear T S L) (N.quant true)
    let d := M.coeff N E 1
    d ≠ 0 ∧ M.coeff N E 2 = d^2 ∧
    IsNilpotent (A.f₁.e (Q k I) - d • Q k J) ∧
    IsNilpotent (A.f₁.e (base (U k I)) - d^2 • base (U k J)) ∧
    L.e.symm (Q k J) = d⁻¹ • Q k I ∧
    L.e.symm (base (U k J)) = (d⁻¹)^2 • base (U k I) ∧
    (∀ v, L.e.symm (base (sectionOne v)) = base (sectionOne ((oddGL L).symm v))) ∧
    Taylor.Input T T f (M.quant true) t ∧
    (insertionBar T.g t).comp (insertionBar T.g t) = 0 ∧ Function.Bijective (expand f) ∧
    (∀ i j, f [i] j - (Finsupp.single i (1:k)) j ≠ 0 → T.e i < T.e j) := by
  dsimp only
  rw [(M.signed_scalar N E).1,(M.signed_scalar N E).2]
  rw [← Units.val_inv_eq_inv_val]
  have A := M.oddInput N E
  obtain ⟨_,q,u,p,r,s,a,b,_,c,_⟩ := A.odd_bar
  exact ⟨Units.ne_zero _,rfl,q,u,r,s,p,a,transfer_sq M.src.oddFrame N.src.oddFrame
    A.odd.toStrict (N.squares true).1,b,c⟩

end Node
#print axioms Node.normalize_even
#print axioms Node.normalize_odd
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
