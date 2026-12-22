import HigherReconstruction.HHBlockField
import HigherReconstruction.GZAdicSplitBasic
/-! # Split simple division factors over an algebraically closed base
The algebraically closed field input is precisely the polynomial root condition.
No assertion about the radical of an endomorphism ring is included here. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.AdicRadical
open scoped Classical
universe u
variable {k D : Type u} [Field k] [DivisionRing D] [Algebra k D] [Module.Finite k D]

theorem scalar_division_surjective (roots : HHPrimitive.Block.RootCondition k) :
    Function.Surjective (algebraMap k D) := by
  intro x
  let M : D →ₗ[k] D := LinearMap.mulLeft k x
  obtain ⟨μ,v,hv,he⟩ := HHPrimitive.Block.eigen roots D M
  change x*v = μ • v at he
  have hz : (x - algebraMap k D μ) * v = 0 := by
    rw [sub_mul,he,Algebra.smul_def,sub_self]
  exact ⟨μ,(sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hv)).symm⟩

def scalar_division (roots : HHPrimitive.Block.RootCondition k) : D ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k D)
    ⟨(algebraMap k D).injective, scalar_division_surjective roots⟩).symm

@[simp] theorem scalar_division_apply (roots : HHPrimitive.Block.RootCondition k) (c : k) :
    scalar_division (D:=D) roots (algebraMap k D c) = c :=
  AlgEquiv.symm_apply_apply _ _

variable {A V : Type u} [Ring A] [Algebra k A] [Fintype V]
    {B : V → Type u} [∀ i, DivisionRing (B i)] [∀ i, Algebra k (B i)]
    [∀ i, Module.Finite k (B i)]

def split_division_factors (roots : HHPrimitive.Block.RootCondition k)
    (b : (A ⧸ radical A) ≃ₐ[k] ∀ i, B i) :
    (A ⧸ radical A) ≃ₐ[k] (V → k) :=
  b.trans (AlgEquiv.piCongrRight (fun i => scalar_division (D:=B i) roots))

omit [Fintype V] in
theorem split_division_marked (roots : HHPrimitive.Block.RootCondition k)
    (b : (A ⧸ radical A) ≃ₐ[k] ∀ i, B i) (e : V → A)
    (h : ∀ i, b ((Ideal.Quotient.mk (radical A)) (e i)) = Pi.single i 1) (i : V) :
    split_division_factors roots b ((Ideal.Quotient.mk (radical A)) (e i)) = Pi.single i 1 := by
  funext j
  change scalar_division roots ((b ((Ideal.Quotient.mk (radical A)) (e i))) j) = _
  rw [h]
  by_cases eq : j = i
  · subst j; simp
  · rw [Pi.single_eq_of_ne eq,Pi.single_eq_of_ne eq,map_zero]

#print axioms scalar_division_surjective
#print axioms split_division_marked
end HigherReconstruction.PCDual.GZ.AdicRadical

