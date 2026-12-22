import HigherReconstruction.HHAngularGraphCount
import HigherReconstruction.OddRoofPolyPure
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
namespace Edge
open Graph
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 140000
open Graph.Angular
open scoped Classical
variable {K : Type z} [Field K] {m : ℕ}
namespace Geometry
open HigherReconstruction.OddRoof.DiscChart
variable (G : Geometry K k) (P : Palette k I)
/-! Identify the multi-vertex part before summing any quadrature
or substituting the formal potential. Coefficients are kept in order.
The factorial removes the divided Taylor normalization already inside
the actual integrated geometry (the caller subsequently divides by n!). -/

def sourceKey (a : Graph.Angular.Mon I) : Weight.Key I := ⟨∅,1,a.val⟩

def pureTerms (js : List (Weight.Key I)) (m : ℕ) : List (Summand P) :=
  (((G.family P).rows m).filter (fun t => t.labels.map sourceKey == js)).map
    (fun t => t.graph.asTerm)

def pureRow (js : List (Weight.Key I)) : Arrays P :=
  (js.length.factorial : k) • Unfold.lift false P.g P.g 1
    (fun w => Graph.correction (G.pureTerms P js w.length) w)

theorem pureRow_at (js : List (Weight.Key I)) (w : List (E P)) :
    G.pureRow P js w = (js.length.factorial : k) •
      Unfold.lift false P.g P.g 1 (fun v => Graph.correction
        ((((G.family P).rows v.length).filter (fun t => t.labels.map sourceKey == js)).map
        (fun t => t.graph.asTerm)) v) w := rfl

variable {P}

theorem actual_raw (D : Graph.Angular.Family K P) (h : MvPowerSeries I k) (w : List P.S)
    (n : ℕ) (hn : 1 ≤ n) :
    Graph.correction (((D.actual h).terms w.length).filter
      (fun J => J.shape.valence.length == n+1)) w =
    Graph.correction (((D.raw h).terms w.length).filter
      (fun J => J.shape.valence.length == n+1)) w := by
  by_cases e : 3 ≤ w.length
  · have l : ((Graph.Star.nodes P D.twist h e).filter
        (fun J => J.shape.valence.length == n+1)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro J hj eq
      have u : J.shape.valence.length = n+1 := beq_iff_eq.mp eq
      have v := Graph.Star.one P D.twist h e J hj
      omega
    simp only [Family.actual,Graph.Star.network]
    rw [dif_pos e,Family.rest,List.filter_append,l,List.nil_append]
  · exact (Graph.vanish _ (not_le.mp e)).trans (Graph.vanish _ (not_le.mp e)).symm

theorem term_evidence (js : List (Weight.Key I)) (m : ℕ) (J : Summand P)
    (h : J ∈ G.pureTerms P js m) :
    ∃ t ∈ (G.family P).rows m, t.labels.map sourceKey = js ∧ t.graph.asTerm = J := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  obtain ⟨p,q⟩ := List.mem_filter.mp ht
  exact ⟨t,p,beq_iff_eq.mp q,rfl⟩

#print axioms pureRow_at
#print axioms actual_raw
#print axioms term_evidence
end Geometry
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
