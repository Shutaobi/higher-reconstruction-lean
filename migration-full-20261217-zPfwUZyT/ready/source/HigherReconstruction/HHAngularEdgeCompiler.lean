import HigherReconstruction.HHAngularEdgeTickets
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
/-! First derivative with no degrees left over after suspension for
purely exterior derivatives, and the actual coefficient -1/n! of -h. -/
open Graph.Angular MvPowerSeries
open scoped Classical
variable {n : ℕ} (T : Palette k I) (h : MvPowerSeries I k) (hn : 3 ≤ n)
    (w : List T.S) (e : w.length = n)

def pureTwist : Graph.Star.Twists T := fun _ _ _ _ => 0

theorem no_cross (a : Fin n → I) : Graph.Star.crossing T (pureTwist T) a w = 0 := by
  simp only [Graph.Star.crossing,pureTwist,mul_zero]
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.map_cons,List.sum_cons,ih,add_zero]

include e in
theorem oneEntry (a : Graph.Star.Label I n) :
    (Graph.Star.entry T (pureTwist T) h hn a).eval w =
      -(n.factorial:k)⁻¹ • coeff a.1.val h •
        finalProduct T (fire (cut T) (output (straight n) a) (word w)) := by
  let f : Fin n → I := Smith.representative a.1 ∘ a.2
  have b : ∀ p ∈ output (straight n) a, p.1 < w.length :=
    fun p hp => by rw [e];exact straight_lt f p hp
  rw [fire_run T _ _ b,e]
  change (koszulSign k (Graph.Star.crossing T (pureTwist T) f w) *
      (-coeff a.1.val h / (n.factorial:k))) •
        Graph.encode T (Graph.inside [[]] * Graph.run T (Graph.Star.targets f) w) =
      _ • _ • Graph.encode T (Graph.run T (columns n (flags Fin.val f)) w)
  rw [no_cross,sign_zero,one_mul,Graph.inside_ok _ (by simp),one_mul,
    straight_cols,smul_smul]
  congr 1
  ring

include e in
theorem stars :
    Graph.correction (Graph.Star.nodes T (pureTwist T) h hn) w =
      compute T h (oneSource k n) (word w) := by
  rw [Graph.correction,Graph.Star.nodes,List.map_map,Finset.sum_map_toList,
    compute,LinearMap.comp_apply,LinearMap.comp_apply,decorate_word,map_smul,map_smul,
    dispatch_apply]
  rw [show (oneSource k n).coefficient (w.map T.g) = -(n.factorial:k)⁻¹ from rfl,
      show (oneSource k n).sources = [straight n] from rfl,sequence,sequence]
  rw [vertex_tickets,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul]
  exact oneEntry T h hn w e a

#print axioms oneEntry
#print axioms stars
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof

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
/-! One common alphabet-free angular scheme, indexed by output arity.
For each alphabet generate literal multi-vertex graph integrals and the
native normalized first row. Discarded strata (internal arrows or missed
external vertices) are zero by Graph.inside_bad or Data.missed. -/
open Graph.Angular
open scoped Classical
variable {K : Type z} [Field K] {n : ℕ}

structure Geometry (K : Type z) [Field K] (k : Type u) [Field k] where
  rows : (n : ℕ) → List (Template K k n)

namespace Geometry
variable (G : Geometry K k) (T : Palette k I)

def family : Family K T where
  twist := pureTwist T
  rows n := (G.rows n).flatMap fun P => P.list T
  arity n term h := by
    obtain ⟨P,_,e⟩ := List.mem_flatMap.mp h
    exact P.list_arity T term e

def recipe : Recipe k where
  rows n := oneSource k n :: (G.rows n).map Template.integrated
  admissible n hn p hp := by
    rcases List.mem_cons.mp hp with rfl | h
    · exact one_valid hn
    obtain ⟨P,_,rfl⟩ := List.mem_map.mp h
    exact P.integrated_valid

theorem higher (u : List (Template K k n)) (h : MvPowerSeries I k)
    (w : List T.S) (e : w.length = n) :
    ((u.flatMap fun P => P.list T).map fun A => (A.atSeries h).asTerm.eval w).sum =
      batch T h (u.map Template.integrated) (word w) := by
  induction u with
  | nil => rfl
  | cons P u ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,P.compiled T h w e,ih,List.map_cons]
    simp only [batch,List.map_cons,List.sum_cons,LinearMap.add_apply]

theorem reads : G.recipe.Reads (G.family T) := by
  intro h w e
  rw [Graph.Network.higher _ e]
  have p : ((G.family T).actual h).terms w.length =
      Graph.Star.nodes T (pureTwist T) h e ++ ((G.family T).raw h).terms w.length := by
    simp only [Family.actual,Graph.Star.network]
    rw [dif_pos e,Family.rest]
    rfl
  rw [p,Graph.correction,List.map_append,List.sum_append]
  have b : ((Graph.Star.nodes T (pureTwist T) h e).map fun a => a.eval w).sum =
      compute T h (oneSource k w.length) (word w) := stars T h e w rfl
  rw [b]
  have y : ((((G.family T).raw h).terms w.length).map fun a => a.eval w).sum =
      batch T h ((G.rows w.length).map Template.integrated) (word w) := by
    simp only [Family.raw,Graph.Angular.network,Family.angular,List.map_map,
      Function.comp_def]
    exact higher T (G.rows w.length) h w rfl
  rw [y]
  simp only [recipe,batch,List.map_cons,List.sum_cons,LinearMap.add_apply]

#print axioms reads
end Geometry
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof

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
open Graph.Angular LinearRoof DiagonalMixed
variable {K : Type z} [Field K]

namespace Geometry
variable (G : Geometry K k) {T : Palette k I} {R : Palette k J}
    {h : MvPowerSeries I k} {h' : MvPowerSeries J k} {M : ℤ} {d : Bool}

theorem endpoint (L : Unary.Strict (evenWeights k I) (evenWeights k J)) (v : MvPowerSeries J k) :
    Unary.Taylor.transfer (Unary.Taylor.linear T.evenFrame R.evenFrame L)
      (evenPoint R ((G.family R).actual v)) =
    evenPoint T ((G.family T).actual (normalized L v)) :=
  G.recipe.endpoint _ _ (G.reads T) (G.reads R) L v

theorem within (hc' : h' ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (p : AngularLink (G.family T) (G.family R) d M h h') :
    Recipe.SameFamily (G.family T) (G.family R) d M h h' :=
  G.recipe.same _ _ (G.reads T) (G.reads R) hc' p

theorem signed (P : Unary.Strict (oddWeights k I) (oddWeights k J))
    (p : Signed T R ((G.family T).actual h) ((G.family R).actual h') M P) :
    Joined T .even M (evenPoint T ((G.family T).actual h))
      (evenPoint T ((G.family T).actual (normalized (downstairs P) h'))) := by
  have j := p.2.2.2.2.2.2
  rw [G.endpoint] at j
  exact j

#print axioms endpoint
#print axioms within
#print axioms signed
end Geometry
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
