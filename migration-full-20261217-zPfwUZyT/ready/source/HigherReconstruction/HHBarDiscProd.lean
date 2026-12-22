import HigherReconstruction.HHBarDiscHit
import HigherReconstruction.HHBarDiscArity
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

/-! Evaluate all incoming derivatives on each external argument.
The scalar inputs at internal vertices really are θ-constant, not
assumed annihilated by vertical edges. -/
namespace Graph

def inside : List (List I) → Exterior k I
  | [] => 1
  | v::vs => hit v 1 * inside vs

theorem inside_ok (vs : List (List I)) (h : ∀ v ∈ vs, v = []) : inside (k:=k) vs = 1 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [inside,h v List.mem_cons_self,hit,one_mul]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem inside_bad {vs : List (List I)} (h : inside (k:=k) vs ≠ 0) :
    ∀ v ∈ vs, v = [] := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [inside] at h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | e
    · by_contra l
      exact h (by rw [hit_one l,zero_mul])
    · exact ih (fun r => h (by rw [r,mul_zero])) u e

variable (T : Palette k I)
def run : List (List I) → List T.S → Exterior k I
  | [],[] => 1
  | v::vs,a::w => hit v a.val * run vs w
  | _,_ => 0

theorem match_len {vs : List (List I)} {w : List T.S} (e : run T vs w ≠ 0) :
    w.length = vs.length := by
  induction vs generalizing w with
  | nil => cases w <;> simp_all [run]
  | cons v vs ih =>
    cases w with
    | nil => exact False.elim (e rfl)
    | cons a w =>
      rw [run] at e
      have c := ih (w:=w) (fun r => e (by rw [r,mul_zero]))
      rw [List.length_cons,List.length_cons,c]

theorem run_unit {vs : List (List I)} (h : ∀ v ∈ vs, v ≠ []) {w : List T.S}
    (e : T.u ∈ w) : run T vs w = 0 := by
  induction vs generalizing w with
  | nil => cases w <;> simp_all [run]
  | cons v vs ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      rw [run]
      rcases List.mem_cons.mp e with rfl | e
      · change hit v (1:Exterior k I) * _ = _
        rw [hit_one (h v List.mem_cons_self),zero_mul]
      · rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) e,mul_zero]

theorem run_degree (vs : List (List I)) (w : List T.S) :
    run T vs w ∈ layer k I
      (degree T.g w + (w.length:ℤ) - ((vs.map List.length).sum : ℕ)) := by
  induction vs generalizing w with
  | nil =>
    cases w with
    | nil => simpa [run,BarTriangular.degree] using (layer_one (k:=k) (I:=I))
    | cons => exact Submodule.zero_mem _
  | cons v vs ih =>
    cases w with
    | nil => exact Submodule.zero_mem _
    | cons a w =>
      have hx : a.val ∈ layer k I (T.size a : ℤ) := by
        rw [← T.word_eq a]
        exact layer_gen _
      have t := layer_mul (hit_layer v hx) (ih w)
      rw [run]
      convert t using 2
      simp only [BarTriangular.degree,List.map_cons,List.sum_cons,List.length_cons,
        Nat.cast_add,Nat.cast_succ,Palette.g]
      omega

end Graph

#print axioms Graph.inside_bad
#print axioms Graph.run_unit
#print axioms Graph.run_degree
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
