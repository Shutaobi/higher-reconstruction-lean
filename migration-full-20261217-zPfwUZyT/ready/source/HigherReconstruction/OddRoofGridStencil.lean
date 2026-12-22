import HigherReconstruction.OddRoofGridPure
/-! The coefficient of a labelled term is the product of the actual
entries of −u·f. This comparison precedes summation over the ordered
list and retains duplicate labelled terms and their signs. -/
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
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

open Edge
open Edge.Geometry (sourceKey)
open Graph.Angular (Mon Term specialize)
variable {K : Type*} [Field K] [CharZero k] {G : Geometry K k}
variable {R : Table P} {m n : ℕ}

variable {V L : Type} [AddCommMonoid V] [Module k V] [AddCommMonoid L] [Module k L]

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem quad_map (a : Finset (Key I)) (x : LP k I) (n : ℕ)
    (T : V →ₗ[k] L) (F : List (Key I) → V) :
    quad a x n (fun js => T (F js)) = T (quad a x n F) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [quad_cons,quad_cons,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,← ih]

variable (f : MvPowerSeries I k) (t : Term K P) (v : List P.S)

theorem read_term :
    ((t.labels.map sourceKey).map (fun i => Weight.entry i (Weight.source f))).prod •
      t.graph.asTerm.eval v = (t.atSeries f).asTerm.eval v := by
  have e : (t.labels.map sourceKey).map (fun i => Weight.entry i (Weight.source f)) =
      t.labels.map (specialize f) := by
    rw [List.map_map]
    exact List.map_congr_left (fun i _ => Weight.source_at f i.val)
  rw [e]
  have h : (t.atSeries f).value v = (t.labels.map (specialize f)).prod * t.graph.value v :=
    mul_left_comm _ _ _
  simp only [Graph.Summand.eval,Graph.Angular.Data.asTerm,h,mul_smul]
  rfl

def stencil (U : List (Term K P)) (v : List P.S) (js : List (Key I)) :=
  Graph.correction ((U.filter (fun t => t.labels.map sourceKey == js)).map
    (fun t => t.graph.asTerm)) v

def valued (f : MvPowerSeries I k) (n : ℕ) (U : List (Term K P)) (v : List P.S) :=
  Graph.correction (select P n ((U.map (fun t => t.atSeries f)).map
    Graph.Angular.Data.asTerm)) v

theorem stencil_cons (U : List (Term K P)) :
    stencil (t::U) v =
      (fun js => if t.labels.map sourceKey = js then t.graph.asTerm.eval v else 0)
       + stencil U v := by
  funext js
  by_cases e : t.labels.map sourceKey = js
  · simp [stencil,e,Graph.correction]
  simp [stencil,e,Graph.correction]

theorem valued_cons (U : List (Term K P)) (n : ℕ) :
    valued f n (t::U) v =
      (if (t.labels.map sourceKey).length = n+1 then (t.atSeries f).asTerm.eval v else 0)
       + valued f n U v := by
  have e : (t.labels.map sourceKey).length = (t.atSeries f).asTerm.shape.valence.length := by
    change _ = t.graph.shape.valence.length
    rw [← t.valence,List.length_map,List.length_map]
  rw [e]
  by_cases a : (t.atSeries f).asTerm.shape.valence.length = n+1
  · simp [valued,select,a,Graph.correction]
  simp [valued,select,a,Graph.correction]

#print axioms quad_map
#print axioms read_term
#print axioms stencil_cons
#print axioms valued_cons
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
