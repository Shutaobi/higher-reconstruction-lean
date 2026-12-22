import HigherReconstruction.D5GeoCBKPresentationExt
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Module.Projective

/-! The source Euler form is exactly the symmetric form of the selected
ordinary finite D₅ presentation. No affine extending vertex is inserted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Simples.CBKCompare
open Moment Moment.Transfer Weyl
open scoped TensorProduct
universe u

def edgePair (d g : Vec ℕ) (i j : Index) : ℤ :=
  (d i : ℤ)*g j+(d j : ℤ)*g i

theorem euler_cartan (d g : Vec ℕ) :
    pair d g = 2 * (∑ i, (d i : ℤ)*g i) -
      (edgePair d g 0 1 + edgePair d g 1 2 + edgePair d g 2 3 + edgePair d g 2 4) := by
  simp [pair,orthogonal,edgePair,Fin.sum_univ_succ]
  ring

variable (F B S T : Type u) [Field F] [Ring B] [Algebra F B]
  [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]
  [AddCommGroup T] [Module F T] [Module B T] [IsScalarTower F B T]

omit [Module B S] [IsScalarTower F B S] in
theorem augmentation_projective : Module.Projective B (B ⊗[F] S) := by
  letI : Module.Free B (B ⊗[F] S) := Module.Free.tensor
  infer_instance

theorem exact_aug :
    Function.Exact (Relations (F:=F) (B:=B) (S:=S)).subtype
      (augment (F:=F) (B:=B) (S:=S)) :=
  LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm

/-- CBK (2.3) in the ordinary projective-presentation cokernel for the
same left modules. The displayed source theorem is a named input. -/
def EulerFromPresentation (F : Type u) [Field F] : Prop :=
  ∀ {B : Type u} [Ring B] [Algebra F B] {b : Vec F} (D : Diagram b B), Presented D →
  ∀ (S T : Type u) [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]
      [Module.Finite F S] [AddCommGroup T] [Module F T] [Module B T] [IsScalarTower F B T]
      [Module.Finite F T],
    (Module.finrank F (PresentedExt (F:=F) (B:=B) (S:=S) (T:=T)):ℤ) +
      (2 * (∑ i, (vdim D S i : ℤ) * vdim D T i) -
        (edgePair (vdim D S) (vdim D T) 0 1 +
         edgePair (vdim D S) (vdim D T) 1 2 +
         edgePair (vdim D S) (vdim D T) 2 3 +
         edgePair (vdim D S) (vdim D T) 2 4)) =
      (Module.finrank F (S →ₗ[B] T):ℤ)+Module.finrank F (T →ₗ[B] S)

theorem CBK_of_presentation (p : EulerFromPresentation F) : CBK F := by
  intro B _ _ b D h S T _ _ _ _ _ _ _ _ _ _
  rw [← (extPresentation (F:=F) (B:=B) (S:=S) (T:=T)).finrank_eq,
    euler_cartan]
  exact p D h S T

#print axioms exact_aug
#print axioms augmentation_projective
#print axioms euler_cartan
#print axioms CBK_of_presentation
end HigherReconstruction.D5Contact.Formal.Geometry.Simples.CBKCompare
