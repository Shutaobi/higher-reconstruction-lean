import HigherReconstruction.HHBarSmithTailSeries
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

/-! Smith (16): the rightmost unsuspended argument carries the sign.
The zero-length word determines the squifferential; positive words
are the Taylor maps. Both use one and the same right-only insertion. -/
open KoszulModel (Plain)
open KoszulModel.SmithPi (End₀ E₀)
open scoped Classical
namespace Tail
variable (T : Palette k I) (μ : List T.S → Letters k T.S)

def onVector (w : List T.S) (x : Words k T.S) : Letters k T.S →ₗ[k] Letters k T.S :=
  Finsupp.linearCombination k (fun a => koszulSign k (T.g a + 1) •
    taylor μ (word (w ++ [a]) * x))

def operator (w : List T.S) (x : Words k T.S) : End₀ k I :=
  T.encode.comp ((onVector T μ w x).comp T.decode)

theorem operator_on (w : List T.S) (x : Words k T.S) (a : T.S) :
    operator T μ w x (Palette.down k I a.val) =
      T.encode (koszulSign k (T.g a + 1) • taylor μ (word (w ++ [a]) * x)) := by
  rw [operator,LinearMap.comp_apply,LinearMap.comp_apply,T.decode_word,
    onVector,Finsupp.linearCombination_single,one_smul]

theorem taylor_last (w : List T.S) (a : T.S) :
    taylor μ (word (w ++ [a])) = μ (w ++ [a]) := by
  cases w <;> rw [taylor_word] <;> rfl

theorem operator_empty (w : List T.S) (a : T.S) :
    operator T μ w 1 (Palette.down k I a.val) =
      T.encode (koszulSign k (T.g a + 1) • μ (w ++ [a])) := by
  rw [operator_on,mul_one,taylor_last]

def tensor (w : List T.S) (n : ℕ) (a : Fin n → I) : End₀ k I :=
  operator T μ w (Smith.inputs T.axis (List.ofFn a))

def twist (w : List T.S) : Plain k I := formal (tensor T μ w)
def phi (w : List T.S) : Plain k I := if w = [] then 0 else twist T μ w
def squifferential : Plain k I := twist T μ []

theorem twist_radial (w : List T.S) (n : ℕ) (i j : Leg I) :
    homogeneousComponent n (coeffs (twist T μ w) i j) =
      ∑ a : Fin n → I, MvPowerSeries.C (coeffs (operator T μ w
        (Smith.inputs T.axis (List.ofFn a))) i j) * ∏ r, MvPowerSeries.X (a r) := by
  rw [twist,entry,radial]
  rfl

theorem at_zero (w : List T.S) (a : T.S) :
    KoszulModel.SmithPi.reduce k I (twist T μ w) (Palette.down k I a.val) =
      T.encode (koszulSign k (T.g a + 1) • μ (w ++ [a])) := by
  rw [twist,formal_origin,tensor]
  have e : Smith.inputs T.axis (List.ofFn (Fin.elim0 : Fin 0 → I)) = 1 := by
    simp [Smith.inputs]
  rw [e,operator_empty]

end Tail

#print axioms Tail.operator_on
#print axioms Tail.twist_radial
#print axioms Tail.at_zero
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
