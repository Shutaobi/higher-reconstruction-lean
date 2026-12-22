import HigherReconstruction.HHBarSmithMarkedNear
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
/-! The three families of Stasheff insertions on a marked word
give a single equation *including the empty input*. -/
def total (w : List T.S) : Plain k I :=
  chop w (fun l r => twist T μ l * parity (twist T μ r))

theorem center (s : Unfold.Parity T.g T.g 1 μ) (α : I →₀ ℕ) (a : T.S) (w : List T.S) :
    collect α (fun v : List I => chop w (fun p q =>
      chop (v.map T.gen) (fun l r => ins T μ p (q ++ a::l) r))) =
      ev T α a (total T μ w) := by
  conv_rhs => rw [total,chop,map_list_sum,List.map_map]
  change collect α (fun v : List I => ((splits w).map (fun p =>
    chop (v.map T.gen) (fun l r => ins T μ p.1 (p.2 ++ a::l) r))).sum) = _
  rw [collect_list α (splits w)
    (fun v p => chop (v.map T.gen) (fun l r => ins T μ p.1 (p.2 ++ a::l) r))]
  apply congrArg List.sum
  exact List.map_congr_left (fun p _ => (ev_composite T μ s α a p.1 p.2).symm)

theorem ev_ext {x y : Plain k I} (e : ∀ α a, ev T α a x = ev T α a y) : x = y := by
  apply extracts
  intro α
  have d : (extract α x).comp T.encode = (extract α y).comp T.encode := by
    apply Finsupp.lhom_ext
    intro i r
    rw [LinearMap.comp_apply,LinearMap.comp_apply,T.encode_single,map_smul,map_smul]
    exact congrArg (r • ·) (e α i)
  apply LinearMap.ext
  intro t
  obtain ⟨z,rfl⟩ := T.evaluation.surjective t
  exact LinearMap.congr_fun d z

theorem master {h : P k I} (m0 : μ [] = 0) (s : T.Super μ) (p : T.Potential μ h)
    (w : List T.S) :
    lhs T μ w = total T μ w + if w = [] then CompletedDiagonalOperators.scalar h else 0 := by
  apply ev_ext T
  intro α a
  have z (v : List I) := ins_sum T μ m0 s.stasheff (w ++ a::v.map T.gen)
  have g := congrArg (collect α) (funext z)
  simp only [third_mark,collect_add] at g
  rw [near T μ m0,center T μ s.grade,far T μ m0 s.unit p] at g
  have zero : collect α (fun _ => (0:E₀ k I)) = 0 := by simp [collect]
  rw [zero,add_assoc,neg_add_eq_zero] at g
  rw [map_add,g]
  split
  · rw [ev_apply T α a (CompletedDiagonalOperators.scalar h),extract_scalar,
      LinearMap.smul_apply,Module.End.one_apply]
  · rw [map_zero]

end Tail
#print axioms Tail.ev_ext
#print axioms Tail.master
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
