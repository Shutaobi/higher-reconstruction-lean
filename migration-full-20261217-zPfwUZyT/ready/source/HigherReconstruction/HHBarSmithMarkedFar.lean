import HigherReconstruction.HHBarSmithMarkedDisc
import HigherReconstruction.HHBarSmithPackCenter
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
/-! Linear envelope at any insertion site and the fully gathered
curvature term to the right of the marked input. -/
def sleeve (l r : List T.S) : Letters k T.S →ₗ[k] E₀ k I where
  toFun x := T.encode (taylor μ (BarTriangular.word l * BarTriangular.letter x * BarTriangular.word r))
  map_add' x y := by rw [map_add,mul_add,add_mul,map_add,map_add]
  map_smul' c x := by rw [map_smul,mul_smul_comm,smul_mul_assoc,map_smul,map_smul]; rfl

theorem sleeve_single (l r : List T.S) (b : T.S) :
    sleeve T μ l r (Finsupp.single b 1) = T.encode (μ (l ++ [b] ++ r)) := by
  change T.encode (taylor μ (BarTriangular.word l * BarTriangular.letter (Finsupp.single b 1) * BarTriangular.word r)) = _
  rw [letter_single,one_smul,← BarTriangular.word_append,← BarTriangular.word_append,taylor_word]
  cases l <;> rfl

def ins (l m r : List T.S) := koszulSign k (degree T.g r) • sleeve T μ l r (μ m)

theorem ins_sum (m0 : μ [] = 0) (h : Smith.Eq2 T.g μ) (w : List T.S) :
    third w (ins T μ) = 0 := by
  rw [← middle w _ (by intro l r; rw [ins,m0,map_zero,smul_zero])]
  have z := congrArg T.encode ((Smith.eq2_sum _ _).mp h w)
  rw [map_list_sum,List.map_map,map_zero] at z
  simp only [Function.comp_def,Smith.suffixAt,map_smul] at z
  exact z

theorem sleeve_strict (s : T.StrictRight μ) (w : List T.S) (a : T.S) (l r : List I)
    (e : w ≠ [] ∨ l ≠ [] ∨ r ≠ []) :
    sleeve T μ (w ++ a :: l.map T.gen) (r.map T.gen) (Finsupp.single T.u 1) = 0 := by
  rw [sleeve_single,s.higher,map_zero]
  · simp only [List.length_append,List.length_cons,List.length_map,List.length_nil]
    rcases e with e|e|e <;> have h := List.length_pos_of_ne_nil e <;> omega
  · simp

theorem inner (m0 : μ [] = 0) {h : P k I} (p : T.Potential μ h) (β : I →₀ ℕ)
    (w : List T.S) (a : T.S) (l r : List I) :
    collect β (fun m => ins T μ (w ++ a::l.map T.gen) (m.map T.gen) (r.map T.gen)) =
      coeff β h • sleeve T μ (w ++ a::l.map T.gen) (r.map T.gen) (Finsupp.single T.u 1) := by
  simp only [ins,degree_gen T,sign_zero,one_smul]
  rw [← map_collect (sleeve T μ _ _) (fun v => μ (v.map T.gen)),
    disc_gather T μ m0 p,map_smul]

theorem far (m0 : μ [] = 0) (s : T.StrictRight μ) {h : P k I} (p : T.Potential μ h)
    (α : I →₀ ℕ) (w : List T.S) (a : T.S) :
    collect α (fun v : List I => third (v.map T.gen) (fun l m r => ins T μ (w ++ a::l) m r)) =
      if w = [] then coeff α h • Palette.down k I a.val else 0 := by
  simp only [third_map]
  rw [gather_center,inner T μ m0 p]
  · split
    · next e =>
      subst w
      rw [sleeve_single]
      change coeff α h • T.encode (μ [a,T.u]) = _
      rw [s.last,T.encode_single,one_smul]
    · next e => rw [sleeve_strict T μ s w a [] [] (.inl e),smul_zero]
  · intro β l r e
    rw [inner T μ m0 p,sleeve_strict T μ s w a l r (.inr e),smul_zero]

end Tail
#print axioms Tail.ins_sum
#print axioms Tail.far
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
