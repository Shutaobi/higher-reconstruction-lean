import HigherReconstruction.OddRoofFlowSeries
/-! Exact disintegration of the existing normalized graph sum by
number of aerial vertices. The binary product is removed before
forming rows, including in arities zero through two. -/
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


open Graph
variable (P : Palette k I) (N : Network P)

def select (n : ℕ) (G : List (Summand P)) :=
  G.filter (fun J => J.shape.valence.length == n+1)

theorem counted (n : ℕ) (J : Summand P) (G : List (Summand P)) (w : List P.S) :
    correction (select P n (J::G)) w =
      (if n = J.shape.valence.length-1 then J.eval w else 0) + correction (select P n G) w := by
  have := J.shape.active
  by_cases e : J.shape.valence.length = n+1
  · simp [select,e,correction]
  simp [select,e,correction,show n ≠ J.shape.valence.length - 1 by omega]

theorem absent (J : Summand P) (w : List P.S) (h : w.length < J.shape.valence.length + 2) :
    J.eval w = 0 := by
  apply Finsupp.ext
  intro b
  change J.eval w b = 0
  exact Classical.byContradiction fun e =>
    (not_le.mpr h) (J.support (Finsupp.mem_support_iff.mpr e)).1

theorem counted_sum (G : List (Summand P)) (w : List P.S) {m : ℕ} (e : w.length ≤ m+2) :
    correction G w = ∑ n ∈ range m, correction (select P n G) w := by
  induction G with
  | nil => simp [select,correction]
  | cons J G ih =>
    change J.eval w + correction G w = _
    simp_rw [counted]
    rw [sum_add_distrib,ih]
    by_cases h : w.length < J.shape.valence.length + 2
    · simp [absent P J w h]
    have hn : J.shape.valence.length-1 < m := by have := J.shape.active; omega
    simp [hn]

def angularRow (n : ℕ) : Arrays P :=
  lift false P.g P.g 1 (fun w => correction (select P n (N.terms w.length)) w)

theorem even_low {w : List (E P)} (h : w.length < 3) : evenPoint P N w = 0 := by
  rw [evenPoint,Pi.sub_apply,sub_eq_zero]
  match w with
  | [] => exact uncurved_graph P N false
  | [x] => exact (P.to_even N.minimal).zero x
  | [x,y] => exact (P.to_even N.minimal).pair x y
  | _::_::_::_ => simp only [List.length_cons] at h; omega

theorem actual_sum (w : List (E P)) {m : ℕ} (e : w.length ≤ m+2) :
    evenPoint P N w = ∑ n ∈ range m, angularRow P N n w := by
  by_cases h : w.length < 3
  · rw [even_low P N h]
    symm
    apply sum_eq_zero
    intro n _
    rw [angularRow,lift,vanish _ (show (w.map Prod.fst).length < 3 by rwa [List.length_map]),
      map_zero,smul_zero]
  have hz : mu₀ P w = 0 := by
    match w with
    | [] | [_] | [_,_] => simp at h
    | _::_::_::_ => rfl
  have he : 3 ≤ (w.map Prod.fst).length := by rw [List.length_map];omega
  rw [evenPoint,Pi.sub_apply,hz,sub_zero,operations,lift,N.higher he,
    counted_sum P _ _ (m:=m) (by rwa [List.length_map]),map_sum,smul_sum]
  rfl

#print axioms counted
#print axioms absent
#print axioms counted_sum
#print axioms even_low
#print axioms actual_sum
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
