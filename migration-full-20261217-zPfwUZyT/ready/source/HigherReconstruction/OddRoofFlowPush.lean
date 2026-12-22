import HigherReconstruction.OddRoofFlowRows
import HigherReconstruction.OddRoofFlowExchange
/-! A filtered Taylor rule acts on points and completed one-forms.
The formulas use the same coefficient operator at both endpoints;
there is no auxiliary vertex map or path-choice parameter. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}


namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}


def star (x : LP k I) := total P W 1 (T.pointRow x)
def alpha (a : ℕ → LP k I) := sumIn P W 1 (T.alphaRow a)
def beta (a b : ℕ → LP k I) := sumIn P W 0 (T.betaRow a b)

theorem star_positive (h : x ∈ Weight.Pos k I W 1) :
    T.star x ∈ Pos P .even (W:ℤ) 1 := (T.point_grows h).spec.1

theorem star_cut (h : x ∈ Weight.Pos k I W 1) (m : ℕ) :
    T.star x - ∑ n ∈ range m, T.pointRow x n ∈ tail P .even (W:ℤ) ((m:ℤ)+1) 1 :=
  (T.point_grows h).cut m

theorem alpha_complete (ha : Weight.Stream W 1 a) :
    Adic P .even (W:ℤ) 1 (T.alpha a) :=
  sumIn_adic (T.alpha_grows ha) (T.alpha_adic ha)

theorem beta_complete (ha : Weight.Stream W 1 a) (hb : Weight.Stream W 0 b) :
    Adic P .even (W:ℤ) 0 (T.beta a b) :=
  sumIn_adic (T.beta_grows ha hb) (T.beta_adic ha hb)

theorem alpha_cut (ha : Weight.Stream W 1 a) (m t : ℕ) :
    T.alpha a t - ∑ n ∈ range m, T.alphaRow a n t ∈ tail P .even (W:ℤ) ((m:ℤ)+1) 1 :=
  (T.alpha_grows ha t).cut m

theorem beta_cut (ha : Weight.Stream W 1 a) (hb : Weight.Stream W 0 b) (m t : ℕ) :
    T.beta a b t - ∑ n ∈ range m, T.betaRow a b n t ∈ tail P .even (W:ℤ) ((m:ℤ)+1) 0 :=
  (T.beta_grows ha hb t).cut m

theorem start (a : ℕ → LP k I) : T.alpha a 0 = T.star (a 0) := by
  unfold alpha sumIn star
  rw [show (fun n => T.alphaRow a n 0) = T.pointRow (a 0) from funext (T.row_start a)]

theorem finish (ha : Weight.Stream W 1 a) (h : Weight.AtOne W a x) :
    Reaches P .even (W:ℤ) 1 (T.alpha a) (T.star x) := by
  have e := (Weight.reaches_iff ha).mpr h
  obtain ⟨y,hy,ey⟩ := Weight.reaches_exists ha
  have hx : x ∈ Weight.Pos k I W 1 := (Weight.reaches_unique e ey).symm ▸ hy
  exact sumIn_finish (T.alpha_grows ha) (T.point_grows hx) (T.row_finish ha hx e)

#print axioms star_positive
#print axioms star_cut
#print axioms alpha_complete
#print axioms beta_complete
#print axioms alpha_cut
#print axioms beta_cut
#print axioms start
#print axioms finish
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
