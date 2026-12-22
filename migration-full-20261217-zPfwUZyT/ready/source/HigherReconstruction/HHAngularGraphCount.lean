import HigherReconstruction.HHAngularEdgeCompiler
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
variable (G : Geometry K k) (T : Palette k I)
/-! Keep the number of aerial vertices through the actual CF compiler.
The first row uses the signed HKR node and all higher rows retain
their exact, alphabet-independent geometry. -/

theorem twist : (G.family T).twist = pureTwist T := rfl

theorem by_count (n : ℕ) (u : List (Template K k m)) :
    ((u.flatMap (fun p => p.list T)).filter
      (fun X => X.graph.shape.valence.length == n)) =
    (u.filter (fun p => p.integrated.sources.length == n)).flatMap (fun p => p.list T) := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    have count : ∀ X ∈ p.list T, X.graph.shape.valence.length = p.integrated.sources.length := by
      intro X hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      exact List.length_map (as:=p.diagram.sources) Source.n
    rw [List.flatMap_cons,List.filter_append,ih]
    by_cases e : p.integrated.sources.length = n
    · rw [List.filter_cons_of_pos (by exact beq_iff_eq.mpr e),List.flatMap_cons]
      rw [List.filter_eq_self.mpr (fun X hx => beq_iff_eq.mpr ((count X hx).trans e))]
    · rw [List.filter_cons_of_neg (by exact fun he => e (beq_iff_eq.mp he))]
      rw [List.filter_eq_nil_iff.mpr (fun X hx he =>
        e ((count X hx).symm.trans (beq_iff_eq.mp he))),List.nil_append]

theorem higher_count (h : MvPowerSeries I k) (w : List T.S) (n : ℕ) :
    Graph.correction ((((G.family T).raw h).terms w.length).filter
      (fun J => J.shape.valence.length == n)) w =
    batch T h (((G.rows w.length).map Template.integrated).filter
      (fun D => D.sources.length == n)) (word w) := by
  simp only [Family.raw,Graph.Angular.network,Family.angular,family,List.filter_map,
    List.map_map,Function.comp_def]
  change Graph.correction (((((G.rows w.length).flatMap (fun p => p.list T)).filter
    (fun X => X.graph.shape.valence.length == n))).map (fun A => (A.atSeries h).asTerm)) w = _
  rw [by_count T,Graph.correction,List.map_map]
  exact higher T ((G.rows w.length).filter (fun p => p.integrated.sources.length == n)) h w rfl

theorem singleton_count (h : MvPowerSeries I k) (w : List T.S) (e : 3 ≤ w.length)
    (n : ℕ) :
    Graph.correction ((Graph.Star.nodes T (pureTwist T) h e).filter
      (fun J => J.shape.valence.length == n)) w =
    batch T h ([oneSource k w.length].filter (fun D => D.sources.length == n)) (word w) := by
  by_cases he : 1 = n
  · subst n
    have t : (oneSource k w.length).sources.length = 1 := rfl
    rw [List.filter_eq_self.mpr (fun J hj =>
      beq_iff_eq.mpr (Graph.Star.one T (pureTwist T) h e J hj)),
      List.filter_cons_of_pos (by exact beq_iff_eq.mpr t),List.filter_nil,
      stars T h e w rfl,batch,List.map_singleton,List.sum_singleton]
  · have t : (oneSource k w.length).sources.length ≠ n := he
    rw [List.filter_eq_nil_iff.mpr (fun J hj hq => he
        ((Graph.Star.one T (pureTwist T) h e J hj).symm.trans (beq_iff_eq.mp hq))),
      List.filter_cons_of_neg (by exact fun ht => t (beq_iff_eq.mp ht))]
    rfl

theorem filtered (h : MvPowerSeries I k) (w : List T.S) (n : ℕ) :
    Graph.correction ((((G.family T).actual h).terms w.length).filter
      (fun J => J.shape.valence.length == n+1)) w =
    if 3 ≤ w.length then batch T h ((G.recipe.rows w.length).filter
      (fun D => D.sources.length == n+1)) (word w) else 0 := by
  by_cases e : 3 ≤ w.length
  · have p : ((G.family T).actual h).terms w.length =
        Graph.Star.nodes T (pureTwist T) h e ++ ((G.family T).raw h).terms w.length := by
      simp only [Family.actual,Graph.Star.network]
      rw [dif_pos e,Family.rest]
      rfl
    have u : G.recipe.rows w.length = [oneSource k w.length] ++
        (G.rows w.length).map Template.integrated := rfl
    rw [if_pos e,p,u,List.filter_append,List.filter_append]
    have l := singleton_count T h w e (n+1)
    have r := G.higher_count T h w (n+1)
    simpa only [Graph.correction,batch,List.map_append,List.sum_append,LinearMap.add_apply]
      using congrArg₂ (·+·) l r
  · simp only [Family.actual,Graph.Star.network,dif_neg e,if_neg e]
    rfl

theorem row_support (u : List (Summand T)) (w : List T.S) (n : ℕ) (a : T.S)
    (ha : a ∈ (Graph.correction (u.filter (fun J => J.shape.valence.length == n+1)) w).support) :
    n+3 ≤ w.length ∧ T.g a = degree T.g w + 1 - 2*((n:ℤ)+1) := by
  obtain ⟨J,hJ,e⟩ := Graph.witness ha
  have c := beq_iff_eq.mp (List.mem_filter.mp hJ).2
  have s := J.support e
  rw [c,Nat.cast_add,Nat.cast_one] at s
  exact s

theorem row_zero (u : List (Summand T)) (w : List T.S) (n : ℕ)
    (e : w.length < n+3) :
    Graph.correction (u.filter (fun J => J.shape.valence.length == n+1)) w = 0 := by
  apply Finsupp.ext
  intro a
  by_contra ne
  exact (not_le.mpr e) (row_support T u w n a (Finsupp.mem_support_iff.mpr ne)).1

#print axioms row_support
#print axioms row_zero

#print axioms twist
#print axioms by_count
#print axioms higher_count
#print axioms singleton_count
#print axioms filtered
end Geometry
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
