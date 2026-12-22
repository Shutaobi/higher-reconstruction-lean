import HigherReconstruction.HHAngularCFAdmissible

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration



namespace Cross
namespace Matrix
open Grid.CFSource

namespace Polynomial
open Weight.CellLink (joint joint_total joint_total_support joint_width joint_width_support)
variable {p t q r : ℤ} {v u : Exterior k I}

variable {o : Weight.Labels I} {D : Vertex b m → ℤ} {X : Space k I b m}

/-- Total-degree part over the ordinary polynomial subalgebra. Every
word has a finite linear expression in single-grade pure tensors. -/
def net (o : Weight.Labels I) (p : ℤ) : Submodule k (Space k I b m) :=
  ⨆ D : Vertex b m → ℤ, ⨆ _ : (∑ i,D i)=p, block o D

theorem net_mem (h : X ∈ block o D) : X ∈ net o (∑ i,D i) :=
  (le_iSup₂ (f:=fun Y : Vertex b m → ℤ => fun _ : (∑ i,Y i) = ∑ i,D i =>
    block (k:=k) o Y) D rfl) h

theorem progress (P : Palette k I) (G : Graph b m) (l : List (Slot b m))
    (h : X ∈ block o D) :
    iterate o G D l X ∈ net o ((∑ i,D i)-(l.length:ℤ)) := by
  induction l generalizing X D with
  | nil => simpa [iterate] using net_mem h
  | cons e l ih =>
    rw [iterate,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro r _
    rw [LinearMap.comp_apply]
    have t := ih (step_valid P G e r h)
    rw [advance_degree] at t
    rwa [List.length_cons,Nat.cast_add,Nat.cast_one,add_comm (l.length:ℤ),← sub_sub]

theorem projected_product (x : Vertex b m → LP k I) (h : ∀ i,x i ∈ plane o k (D i))
    (l : List (Vertex b m)) :
    (l.map (Relabel.project o ∘ x)).prod ∈ basePart o k (l.map D).sum := by
  induction l with
  | nil => exact base_one o
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    exact base_mul (projected (h i)) ih

theorem finish_block (h : X ∈ block o D) :
    finish (Relabel.project o) X ∈ basePart o k (∑ i,D i) := by
  refine Submodule.span_induction
    (p:=fun y _ => finish (Relabel.project o) y ∈ basePart o k (∑ i,D i)) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨x,hx,rfl⟩
    rw [finish_word]
    have e := projected_product x hx (vertices b m)
    rw [← List.sum_toFinset _ vertices_unique,vertices_complete] at e
    exact e
  · simp
  · intro x y _ _ h g
    rw [map_add]
    exact Submodule.add_mem _ h g
  intro r y _ h
  rw [map_smul]
  exact Submodule.smul_mem _ _ h

theorem finish_net (h : X ∈ net o p) :
    finish (Relabel.project o) X ∈ basePart o k p := by
  suffices net (b:=b) (m:=m) (k:=k) o p ≤
      (basePart o k p).comap (finish (Relabel.project o)) from this h
  refine iSup₂_le fun d e y hy => ?_
  subst p
  exact finish_block hy

#print axioms net_mem
#print axioms progress
#print axioms projected_product
#print axioms finish_block
#print axioms finish_net
end Polynomial
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
