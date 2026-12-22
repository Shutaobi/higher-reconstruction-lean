import HigherReconstruction.HHBarSmithMarkedCorner
import HigherReconstruction.HHBarSmithMarkedFar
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

namespace Tail
open KoszulModel (Plain)
open KoszulModel.SmithPi (End₀ E₀)
open Smith.Pack
open scoped Classical
variable {α β : I →₀ ℕ}
variable (T : Palette k I) (μ : List T.S → Letters k T.S)
open HigherReconstruction.Characteristic.DiagonalBar (letter_ind letter₀)
abbrev ev (α : I →₀ ℕ) (a : T.S) : Plain k I →ₗ[k] E₀ k I :=
  (LinearMap.applyₗ (R:=k) (M₂:=E₀ k I) (Palette.down k I a.val)).comp (extract α)

theorem ev_apply (α : I →₀ ℕ) (a : T.S) (x : Plain k I) :
    ev T α a x = extract α x (Palette.down k I a.val) := rfl

theorem ev_twist (α : I →₀ ℕ) (a : T.S) (w : List T.S) :
    ev T α a (twist T μ w) =
      collect α (fun v => koszulSign k (T.g a+1) • T.encode (μ (w ++ [a] ++ v.map T.gen))) := by
  rw [ev_apply,extract_twist,collect,LinearMap.sum_apply]
  simp only [at_basis,collect]

theorem signed_action (p : List T.S) (r : List I) (x : Letters k T.S) :
    corner T μ p r (KoszulWick.sign (T.encode x)) =
      sleeve T μ p (r.map T.gen) x := by
  induction x using letter_ind with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,map_add]
  | smul c a hx => rw [map_smul,map_smul,map_smul,hx,map_smul]
  | basis i =>
    rw [letter₀,T.encode_single,one_smul,input_sign,map_smul,at_basis,
      sign_smul_involutive,sleeve_single]

theorem cross (p q : List T.S) (l r : List I) (a : T.S) :
    (corner T μ p r * parity (corner T μ q l)) (Palette.down k I a.val) =
      ins T μ p (q ++ a::l.map T.gen) (r.map T.gen) := by
  change corner T μ p r (KoszulWick.sign (corner T μ q l
    (KoszulWick.sign (Palette.down k I a.val)))) = _
  rw [input_sign,map_smul,at_basis,sign_smul_involutive,signed_action,
    ins,degree_gen T,sign_zero,one_smul,List.append_assoc]
  rfl

theorem eval_list (f : List (End₀ k I)) (x : E₀ k I) :
    f.sum x = (f.map (fun L => L x)).sum := by
  induction f with
  | nil => rfl
  | cons L t ih => rw [List.map_cons,List.sum_cons,List.sum_cons,LinearMap.add_apply,ih]

theorem ev_composite (s : Unfold.Parity T.g T.g 1 μ) (α : I →₀ ℕ) (a : T.S)
    (p q : List T.S) :
    ev T α a (twist T μ p * parity (twist T μ q)) =
      collect α (fun v : List I =>
        chop (v.map T.gen) (fun l r => ins T μ p (q ++ a::l) r)) := by
  rw [ev_apply,extract_composite T μ s,collect,LinearMap.sum_apply]
  simp only [chop_map]
  simp only [collect,chop,eval_list,List.map_map,
    Function.comp_def,cross]

end Tail
#print axioms Tail.signed_action
#print axioms Tail.ev_composite
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
