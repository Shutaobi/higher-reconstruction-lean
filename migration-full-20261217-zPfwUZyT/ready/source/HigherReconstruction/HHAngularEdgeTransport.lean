import HigherReconstruction.HHAngularEdgeDerivative
import HigherReconstruction.HHAngularRoofMiddle
import HigherReconstruction.HHAngularRoofScale
import HigherReconstruction.OddRoofDiscContact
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
/-! A common recipe is the same list of vertex valences, ordered targets,
and scalar weights (as functions of the input degrees) in both bases.
An individual realization only tests formulae in *one* alphabet and
has no transport, comparison, matrix, period, or path as an argument. -/
open HigherReconstruction.OddRoof.DiscChart
open Graph.Angular

structure Valid (n : ℕ) (p : Diagram k) : Prop where
  active : p.sources ≠ []
  cubic : ∀ v ∈ p.sources, 3 ≤ v.n
  target : ∀ v ∈ p.sources, ∀ i, v.slots i < n
  dimension : (p.sources.map Source.n).sum + 2 = 2*p.sources.length+n
  hit : ∀ j < n, ∃ v ∈ p.sources, ∃ i, v.slots i = j

structure Recipe (k : Type u) [Field k] where
  rows : ℕ → List (Diagram k)
  admissible : ∀ n, 3 ≤ n → ∀ p ∈ rows n, Valid n p

namespace Recipe

def product (k : Type u) [Field k] : Diagram k :=
  ⟨[],fun v => koszulSign k (v.headD 0)⟩

def full (C : Recipe k) : ℕ → List (Diagram k)
  | 0 | 1 => []
  | 2 => [product k]
  | n+3 => C.rows (n+3)

variable {K : Type z} [Field K] {K' : Type z'} [Field K']
    {T : Palette k I} {R : Palette k J} (C : Recipe k)
    (D : Family K T) (D' : Family K' R)

def Reads : Prop :=
  ∀ (h : MvPowerSeries I k) (w : List T.S), 3 ≤ w.length →
    (D.actual h).m w = batch T h (C.rows w.length) (word w)

theorem binary (h : MvPowerSeries I k) (a b : T.S) :
    batch T h [product k] (word [a,b]) = koszulSign k (T.g a) • T.times a b := by
  rw [batch,List.map_singleton,List.sum_singleton,compute,LinearMap.comp_apply,
    LinearMap.comp_apply,decorate_word]
  rw [show (product k).sources = [] from rfl,dispatch,LinearMap.id_apply,
    show (product k).coefficient ([a,b].map T.g) = koszulSign k (T.g a) from rfl]
  rw [map_smul,finalProduct,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    join_word,List.map_cons,List.map_singleton,List.prod_cons,List.prod_singleton]
  rfl

theorem row (r : C.Reads D) (h : MvPowerSeries I k) (w : List T.S) :
    taylor (D.actual h).m (word w) = batch T h (C.full w.length) (word w) := by
  rw [taylor_word]
  match w with
  | [] => rfl
  | [i] => exact (D.actual h).minimal.zero i
  | [i,j] => exact ((D.actual h).minimal.pair i j).trans (binary h i j).symm
  | i::j::l::w => exact r h (i::j::l::w) (by simp)

theorem morphism (r : C.Reads D) (r' : C.Reads D')
    (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (h : MvPowerSeries J k) (w : List T.S) :
    taylor (D'.actual h).m (diagonal (finiteLinear L T R).toLinearMap (word w)) =
      finiteLinear L T R (taylor (D.actual (changeVars (evenGL L) h)).m (word w)) := by
  rw [C.row D r,← batch_change]
  apply equal_on_arity
  intro v hv
  rw [C.row D' r',hv]

theorem covariance (r : C.Reads D) (r' : C.Reads D')
    (L : Unary.Strict (evenWeights k I) (evenWeights k J)) (h : MvPowerSeries J k) :
    Unary.Taylor.transfer (finiteLinear L T R) (D'.actual h).m =
      (D.actual (changeVars (evenGL L) h)).m := by
  funext w
  rw [Unary.Taylor.transfer,C.morphism D D' r r',LinearEquiv.symm_apply_apply,taylor_word]
  cases w with
  | nil => exact (Graph.vanish ((D.actual (changeVars (evenGL L) h)).terms 0) (w:=[]) (by simp)).symm
  | cons a w => rfl

#print axioms binary
#print axioms row
#print axioms covariance
end Recipe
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
/-! This is the exact geometric period/contraction junction.
The odd component retains its q multiplier, not just a freely selected u. -/
open HigherReconstruction.OddRoof.DiscChart
open Graph.Angular LinearRoof DiagonalMixed

namespace Recipe
variable {K : Type z} [Field K] {K' : Type z'} [Field K']
    {T : Palette k I} {R : Palette k J} (C : Recipe k)
    (D : Family K T) (D' : Family K' R)
    (r : C.Reads D) (r' : C.Reads D')
    (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    {h : MvPowerSeries I k} {h' : MvPowerSeries J k}
    {d : Bool} {M : ℤ}

include r r' in
theorem transformed_actual (h : MvPowerSeries J k) :
    transformed L T R (D'.actual h) = (D.actual (normalized L h)).m := by
  rw [transformed,changed_actual,C.covariance D D' r r',map_smul]
  rfl

include r r' in
theorem endpoint (h : MvPowerSeries J k) :
    Unary.Taylor.transfer (Unary.Taylor.linear T.evenFrame R.evenFrame L)
      (evenPoint R (D'.actual h)) = evenPoint T (D.actual (normalized L h)) := by
  rw [graph_covariance,C.transformed_actual D D' r r']
  rfl

def SameFamily (d : Bool) (M : ℤ) (h : MvPowerSeries I k) (h' : MvPowerSeries J k) : Prop :=
  ∃ A : Unary.Strict (evenWeights k I) (evenWeights k J),
    Linked T R (D.actual h) (D'.actual h') M A ∧
    (d = true → ∃ P, Signed T R (D.actual h) (D'.actual h') M P ∧ downstairs P = A) ∧
    normalized A h' ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3 ∧
    Polar.Contact (normalized A h') h' ∧
    Joined T .even M (evenPoint T (D.actual h)) (evenPoint T (D.actual (normalized A h')))

include r r' in
theorem same (hc' : h' ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (p : AngularLink D D' d M h h') : SameFamily D D' d M h h' := by
  obtain ⟨A,a,s⟩ := p
  have j := a.2.2
  rw [C.endpoint D D' r r' A h'] at j
  exact ⟨A,a,s,normalized_order A hc',normalized_contact A h',j⟩

include r r' in
theorem contact (hc' : h' ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (p : AngularLink D D' d M h h')
    (take_path : ∀ g ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3,
      Joined T .even M (evenPoint T (D.actual h)) (evenPoint T (D.actual g)) →
        Polar.Contact h g) :
    Polar.Contact h h' := by
  obtain ⟨_,_,_,a,b,j⟩ := C.same D D' r r' hc' p
  exact (take_path _ a j).trans b

#print axioms transformed_actual
#print axioms endpoint
#print axioms same
#print axioms contact
end Recipe
end Edge
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
