import HigherReconstruction.HHBarSmithMarkedCross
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
open KoszulModel (evaluate evaluate_word)

/-! Insertion wholly left of the mark. The change from suspended to
unsuspended right input is responsible for a single minus sign. -/
theorem ev_insert (α : I →₀ ℕ) (a : T.S) (l r : List T.S) (x : Letters k T.S) :
    ev T α a (evaluate (phi T μ) (BarTriangular.word l * BarTriangular.letter x *
      BarTriangular.word r)) =
      koszulSign k (T.g a + 1) •
      collect α (fun v => sleeve T μ l (r ++ a::v.map T.gen) x) := by
  induction x using letter_ind with
  | zero => simp [collect]
  | add x y hx hy =>
    rw [map_add,mul_add,add_mul,map_add,map_add,hx,hy,← smul_add]
    simp only [map_add,collect,Finset.sum_add_distrib]
  | smul c b hx =>
    rw [map_smul,mul_smul_comm,smul_mul_assoc,map_smul,map_smul,hx]
    simp only [map_smul,collect,← Finset.smul_sum]
    rw [smul_comm]
  | basis b =>
    rw [letter₀,letter_single,one_smul,← BarTriangular.word_append,
      ← BarTriangular.word_append,evaluate_word,phi,if_neg (by simp),ev_twist]
    simp only [collect,sleeve_single,List.append_assoc,List.nil_append,List.cons_append,← Finset.smul_sum]

theorem near_term (α : I →₀ ℕ) (a : T.S) (l m r : List T.S) :
    collect α (fun v => ins T μ l m (r ++ a::v.map T.gen)) =
      -ev T α a (evaluate (phi T μ) (Smith.suffixAt T.g μ (l,m,r))) := by
  have d (v : List I) : degree T.g (a::v.map T.gen) = T.g a := by
    change T.g a + degree T.g (v.map T.gen) = T.g a
    rw [degree_gen T,add_zero]
  rw [Smith.suffixAt,map_smul,map_smul,ev_insert,smul_smul,← koszulSign_add,
    ← add_assoc,← neg_sign,neg_smul,neg_neg]
  simp only [ins,degree_append,d,collect,← Finset.smul_sum]

def lhs (w : List T.S) : Plain k I :=
  ((insertionSites w).map fun p => evaluate (phi T μ) (Smith.suffixAt T.g μ p)).sum

theorem near (m0 : μ [] = 0) (α : I →₀ ℕ) (a : T.S) (w : List T.S) :
    collect α (fun v => third w (fun l m r => ins T μ l m (r ++ a::v.map T.gen))) =
      -ev T α a (lhs T μ w) := by
  have z (v : List I) (l r : List T.S) : ins T μ l [] (r ++ a::v.map T.gen) = 0 := by
    rw [ins,m0,map_zero,smul_zero]
  have e (v : List I) := Smith.Pack.middle w
    (fun l m r => ins T μ l m (r ++ a::v.map T.gen)) (z v)
  simp only [← e,lhs,map_list_sum,List.map_map,Function.comp_def]
  rw [collect_list α (insertionSites w)
    (fun v p => ins T μ p.1 p.2.1 (p.2.2 ++ a::v.map T.gen))]
  induction insertionSites w with
  | nil => simp
  | cons p t ih =>
    rcases p with ⟨l,m,r⟩
    rw [List.map_cons,List.sum_cons,near_term,List.map_cons,List.sum_cons,ih,neg_add]

end Tail
#print axioms Tail.near_term
#print axioms Tail.near
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
