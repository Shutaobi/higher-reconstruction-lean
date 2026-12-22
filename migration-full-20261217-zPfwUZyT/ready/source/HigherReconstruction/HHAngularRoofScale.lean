import HigherReconstruction.HHBarCFEnds
import HigherReconstruction.OddRoofGraphComponents
/-! All-row equality under rescaling a *fixed* angular family.
This is stronger than evaluating HKR on a single repeated input:
the two networks have identical shapes, orders, multiplicities and
weight functions on arbitrary exterior words, vertex by vertex. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
universe u v z z'
variable {k : Type u} {I J : Type v} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]
set_option maxHeartbeats 1250000
namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
open Graph.Angular DiagonalMixed
open Graph
variable {T : Palette k I} {K : Type z} [Field K]

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem specialized_scale (c : kˣ) (h : MvPowerSeries I k) (α : Mon I) :
    specialize (c.val • h) α = c.val * specialize h α := by
  rw [specialize,specialize,map_smul,smul_eq_mul,mul_neg]

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem label_product (c : kˣ) (h : MvPowerSeries I k) (L : List (Mon I)) :
    (L.map (specialize (c.val • h))).prod =
      (c^(L.length:ℤ)).val * (L.map (specialize h)).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons,Nat.cast_succ,zpow_add,zpow_one,Units.val_mul,
      List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,specialized_scale,ih]
    ring

omit [CharZero k] in
theorem weight_match {A B : Graph.Summand T}
    (e : A.shape = B.shape) (h : ∀ w, A.weight w = B.weight w) : A = B := by
  cases A
  cases B
  cases e
  cases funext h
  rfl

theorem series_term (c : kˣ) (h : MvPowerSeries I k) (G : Term K T) :
    perVertex c (G.atSeries h).asTerm = (G.atSeries (c.val • h)).asTerm := by
  refine weight_match rfl ?_
  intro w
  change (c^(G.graph.shape.valence.length:ℤ)).val *
    (G.graph.scalar (G.graph.integrate G.graph.top) *
      ((G.labels.map (specialize h)).prod * G.graph.coefficient w)) =
    G.graph.scalar (G.graph.integrate G.graph.top) *
      ((G.labels.map (specialize (c.val • h))).prod * G.graph.coefficient w)
  rw [← G.valence,List.length_map,label_product]
  ring

theorem star_entry (c : kˣ) (h : MvPowerSeries I k) (C : Star.Twists T)
    {j : ℕ} (hj : 3 ≤ j) (a : Star.Label I j) :
    perVertex c (Star.entry T C h hj a) = Star.entry T C (c.val • h) hj a := by
  refine weight_match rfl ?_
  intro w
  change (c^((1:ℕ):ℤ)).val * (koszulSign k (Star.crossing T C
    (Smith.representative a.1 ∘ a.2) w) * (-MvPowerSeries.coeff a.1.val h / (Nat.factorial j:k))) =
    koszulSign k (Star.crossing T C (Smith.representative a.1 ∘ a.2) w) *
      (-MvPowerSeries.coeff a.1.val (c.val • h) / (Nat.factorial j:k))
  rw [Nat.cast_one,zpow_one,map_smul,smul_eq_mul]
  ring

theorem row_change (c : kˣ) (h : MvPowerSeries I k) (D : Family K T) (j : ℕ) :
    ((D.actual h).terms j).map (perVertex c) = (D.actual (c.val • h)).terms j := by
  simp only [Family.actual,Star.network]
  by_cases e : 3 ≤ j
  · rw [dif_pos e,dif_pos e,D.rest,D.rest,List.map_append]
    simp only [Star.nodes,Family.raw,Angular.network,Family.angular,
      List.map_map,Function.comp_def,star_entry,series_term]
  · rw [dif_neg e,dif_neg e,List.map_nil]

theorem changed_actual (c : kˣ) (h : MvPowerSeries I k) (D : Family K T) :
    changed c (D.actual h) = D.actual (c.val • h) :=
  congrArg Network.mk (funext (row_change c h D))

#print axioms series_term
#print axioms star_entry
#print axioms changed_actual
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
