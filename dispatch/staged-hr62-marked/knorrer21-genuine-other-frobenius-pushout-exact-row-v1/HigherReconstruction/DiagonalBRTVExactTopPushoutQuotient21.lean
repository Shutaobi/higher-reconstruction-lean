import HigherReconstruction.FASequence
import Mathlib.LinearAlgebra.Prod

/-! Auxiliary ordinary quotient of the actual span (g,j′).
The signed relation is exactly (-g x,j′x); neither a different
fibre nor an already-distinguished triangle is put into this model. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice

universe u
variable {R A B J S : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup J] [Module R J] [AddCommGroup S] [Module R S]

def topPushoutRelation21 (top : Slice R A J S) (g : A →ₗ[R] B) : A →ₗ[R] (B × J) :=
  (-g).prod top.i

abbrev TopPushoutQuotient21 (top : Slice R A J S) (g : A →ₗ[R] B) : Type u :=
  (B × J) ⧸ LinearMap.range (topPushoutRelation21 top g)

def topPushoutIncl21 (top : Slice R A J S) (g : A →ₗ[R] B) :
    B →ₗ[R] TopPushoutQuotient21 top g :=
  (LinearMap.range (topPushoutRelation21 top g)).mkQ.comp (LinearMap.inl R B J)

def topPushoutFreeLeg21 (top : Slice R A J S) (g : A →ₗ[R] B) :
    J →ₗ[R] TopPushoutQuotient21 top g :=
  (LinearMap.range (topPushoutRelation21 top g)).mkQ.comp (LinearMap.inr R B J)

def topPushoutProj21 (top : Slice R A J S) (g : A →ₗ[R] B) :
    TopPushoutQuotient21 top g →ₗ[R] S :=
  (LinearMap.range (topPushoutRelation21 top g)).liftQ (top.p.comp (LinearMap.snd R B J)) (by
    rintro _ ⟨x,rfl⟩
    change top.p (top.i x) = 0
    exact top.zero x)

theorem topPushout_left21 (top : Slice R A J S) (g : A →ₗ[R] B) (x : A) :
    topPushoutIncl21 top g (g x) = topPushoutFreeLeg21 top g (top.i x) := by
  let K := LinearMap.range (topPushoutRelation21 top g)
  change K.mkQ (g x,0) = K.mkQ (0,top.i x)
  symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero K).mpr
  refine ⟨x,Prod.ext ?_ ?_⟩
  · change -g x = 0-g x
    exact (zero_sub _).symm
  · change top.i x = top.i x-0
    exact (sub_zero _).symm

theorem topPushout_projOnFreeLeg21 (top : Slice R A J S) (g : A →ₗ[R] B) (z : J) :
    topPushoutProj21 top g (topPushoutFreeLeg21 top g z) = top.p z := rfl

theorem topPushout_projOnIncl21 (top : Slice R A J S) (g : A →ₗ[R] B) (y : B) :
    topPushoutProj21 top g (topPushoutIncl21 top g y) = 0 := by
  change top.p 0 = 0
  exact map_zero _

#print axioms topPushoutRelation21
#print axioms topPushoutIncl21
#print axioms topPushoutFreeLeg21
#print axioms topPushoutProj21
#print axioms topPushout_left21
#print axioms topPushout_projOnFreeLeg21
#print axioms topPushout_projOnIncl21
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice
end
