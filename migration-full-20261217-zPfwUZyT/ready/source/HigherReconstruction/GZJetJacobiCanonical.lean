
import HigherReconstruction.GZJetJacobi
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Jacobi Moser
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def literalJacobiRelations (W : Moser.Series k J) : Submodule k (ZeroArray k (gamma q)) :=
  sInf {J0 | zeroBilin.Two J0 ∧
    @IsClosed _ (JetQuotient.sourceTopology k (PathDegree (gamma q) 0)) (J0 : Set _) ∧
    ∀ a, degreeProjection 0 (gradient q W a) ∈ J0}

theorem h0_boundary_eq_jacobi (W : Moser.Series k J) (E : CoefficientDifferential (k:=k) (gamma q))
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p) :
    boundariesZero E = literalJacobiRelations (q:=q) W := by
  refine le_antisymm (le_sInf ?_) (sInf_le ?_)
  · rintro K ⟨h₁,h₂,h₃⟩
    exact boundary_least_closed_ideal E W rev K h₁ h₂ h₃
  · exact ⟨boundaryIdeal E,boundaryZero_closed E,gradient_in_boundary E W rev⟩

theorem jacobi_two (W : Moser.Series k J) :
    (zeroBilin (k:=k) (q:=gamma q)).Two (literalJacobiRelations (q:=q) W) where
  left x y hy := by
    apply Submodule.mem_sInf.mpr
    intro K hk
    have hk' : y ∈ K := sInf_le hk hy
    exact hk.1.left x y hk'
  right x y hx := by
    apply Submodule.mem_sInf.mpr
    intro K hk
    have hk' : x ∈ K := sInf_le hk hx
    exact hk.1.right x y hk'

def literalJacobi (W : Moser.Series k J) : Jacobi.Carrier k :=
  (jacobi_two (q:=q) W).quotient.carrier

def h0Jacobi (W : Moser.Series k J) (E : CoefficientDifferential (k:=k) (gamma q))
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p) :
    (hZeroAlgebra E).T ≃ₐ[k] (literalJacobi (q:=q) W).T := by
  have e := h0_boundary_eq_jacobi W E rev
  let F := Submodule.Quotient.equiv (boundariesZero E) (literalJacobiRelations W)
    (LinearEquiv.refl k (ZeroArray k (gamma q))) (by
      change (boundariesZero E).map LinearMap.id = literalJacobiRelations W
      rwa [Submodule.map_id])
  apply (boundaryIdeal E).quotient.equiv (jacobi_two W).quotient F
  intro x y
  obtain ⟨x,rfl⟩ := (boundariesZero E).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (boundariesZero E).mkQ_surjective y
  rfl

@[simp] theorem h0Jacobi_mk (W : Moser.Series k J) (E : CoefficientDifferential (k:=k) (gamma q))
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (x : ZeroArray k (gamma q)) :
    h0Jacobi W E rev ((boundariesZero E).mkQ x) = (literalJacobiRelations W).mkQ x := rfl

#print axioms h0_boundary_eq_jacobi
#print axioms h0Jacobi
#print axioms h0Jacobi_mk
end HigherReconstruction.PCDual.GZ.Literal

