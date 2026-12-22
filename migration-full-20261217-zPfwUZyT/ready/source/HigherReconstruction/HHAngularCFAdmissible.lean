import HigherReconstruction.HHAngularCFPlaneMaps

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

def block (o : Weight.Labels I) (D : Vertex b m → ℤ) : Submodule k (Space k I b m) :=
  Submodule.span k {z | ∃ x : Vertex b m → LP k I, (∀ u,x u ∈ plane o k (D u)) ∧ z = word x}

theorem lift_valid {F : Module.End k (LP k I)} (v : Vertex b m)
    (g : ∀ x ∈ plane o k (D v), F x ∈ plane o k (D v-r)) (h : X ∈ block o D) :
    liftAt D v r F X ∈ block o (bump D v r) := by
  refine Submodule.span_induction
    (p:=fun y _ => liftAt D v r F y ∈ block o (bump D v r)) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨x,hx,rfl⟩
    rw [liftAt,LinearMap.smul_apply,operate_word]
    apply Submodule.smul_mem
    refine Submodule.subset_span ⟨fun i => (if i=v then F else LinearMap.id) (x i),?_,rfl⟩
    intro i
    by_cases hi : i = v
    · subst i
      simpa only [bump,if_pos rfl] using g _ (hx v)
    simpa only [bump,if_neg hi,if_neg (Ne.symm hi),sub_zero,LinearMap.id_apply] using hx i
  · simp
  · intro x y _ _ h g
    rw [map_add]
    exact Submodule.add_mem _ h g
  intro r y _ h
  rw [map_smul]
  exact Submodule.smul_mem _ _ h

theorem step_valid (P : Palette k I) (G : Graph b m) (e : Slot b m) (r : Option I)
    (h : X ∈ block o D) :
    tauOne o G D e r X ∈ block o (advance G D e r) := by
  rw [tauOne,LinearMap.smul_apply,LinearMap.comp_apply]
  apply Submodule.smul_mem
  exact lift_valid _ (fun _ hx => debited r hx)
    (lift_valid _ (fun _ hx => differentiated P r hx) h)

theorem origin (o : Weight.Labels I) (P : Palette k I)
    (j : Fin (b+1) → Key I) (w : Fin m → E P)
    (hj : ∀ i,0 ≤ (j i).r) (hw : ∀ i,0 ≤ (w i).2) :
    start o P j w ∈ block o (degrees j w) := by
  refine Submodule.subset_span
    ⟨Sum.elim (Grid.CFSource.ordinary k o ∘ j) (fun i => Relabel.slot o 0 (P.basic (w i))),?_,rfl⟩
  rintro (i|i)
  · exact aerial o k _ (hj i)
  · exact ground o P _ (hw i)

#print axioms lift_valid
#print axioms step_valid
#print axioms origin
end Polynomial
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
