import HigherReconstruction.D5GeoCompletedChartEndomorphism

/-! Intersections in the actual ordered cover carry restriction maps on
both the bundle and its endomorphisms. The action commutes with the same
restriction after arbitrary change of scalars. No choice of a matrix
basis or separately compatible central frame is made. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
open Module
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000
variable {B : Type u} [CommRing B] (A T : Type u) [CommRing A] [CommRing T]
    [Algebra B A] [Algebra B T] (V : Type u) [AddCommGroup V] [Module T V]
    [Module B V] [IsScalarTower B T V]

def pullSections : A ⊗[B] V ≃+ (T ⊗[B] A) ⊗[T] V :=
  (TensorProduct.comm B A V).toAddEquiv.trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange B T T V A).symm.toAddEquiv.trans
      (TensorProduct.comm T V (T ⊗[B] A)).toAddEquiv)

theorem pullSections_tmul (a : A) (v : V) :
    pullSections (B:=B) A T V (a ⊗ₜ[B] v) = ((1:T) ⊗ₜ[B] a) ⊗ₜ[T] v := rfl

theorem chartEnd_action [Module.Finite T V] [Module.Projective T V] (a b : A) (f : End T V)
    (v : V) :
    chartEnd (B:=B) A T V (a ⊗ₜ[B] f) (pullSections (B:=B) A T V (b ⊗ₜ[B] v)) =
      pullSections (B:=B) A T V ((a*b) ⊗ₜ[B] f v) := by
  change LinearMap.tensorProductEnd T (T ⊗[B] A) V (((1:T) ⊗ₜ[B] a) ⊗ₜ[T] f)
    (((1:T) ⊗ₜ[B] b) ⊗ₜ[T] v) = ((1:T) ⊗ₜ[B] (a*b)) ⊗ₜ[T] f v
  rw [end_tmul,LinearMap.smul_apply,LinearMap.baseChange_tmul,TensorProduct.smul_tmul',
    smul_eq_mul,Algebra.TensorProduct.tmul_mul_tmul,one_mul]

variable (P : Type u) [CommRing P] [Algebra B P] {W : Type u}
    [AddCommGroup W] [Module P W] [Module B W] [IsScalarTower B P W]

variable {V} in
def pullRestriction (g : V →ₗ[B] W) : (T ⊗[B] A) ⊗[T] V →+ (P ⊗[B] A) ⊗[P] W :=
  (pullSections (B:=B) A P W).toAddMonoidHom.comp
    ((g.baseChange A).toAddMonoidHom.comp (pullSections (B:=B) A T V).symm.toAddMonoidHom)

variable {V}
theorem pullRestriction_apply (g : V →ₗ[B] W) (x : A ⊗[B] V) :
    pullRestriction A T P g (pullSections (B:=B) A T V x) =
      pullSections (B:=B) A P W (g.baseChange A x) := by
  change pullSections (B:=B) A P W (g.baseChange A
    ((pullSections (B:=B) A T V).symm (pullSections (B:=B) A T V x))) = _
  rw [AddEquiv.symm_apply_apply]

theorem pullRestriction_tmul (g : V →ₗ[B] W) (a : A) (v : V) :
    pullRestriction A T P g (pullSections (B:=B) A T V (a ⊗ₜ[B] v)) =
      pullSections (B:=B) A P W (a ⊗ₜ[B] g v) := by
  rw [pullRestriction_apply,LinearMap.baseChange_tmul]

variable (g : V →ₗ[B] W) (ρ : End T V →ₗ[B] End P W)
    (compat : ∀ f : End T V, ∀ v : V, g (f v) = ρ f (g v))
    [Module.Finite T V] [Module.Projective T V] [Module.Finite P W] [Module.Projective P W]

include compat in
theorem pullRestriction_action (x : A ⊗[B] End T V) (y : (T ⊗[B] A) ⊗[T] V) :
    pullRestriction A T P g (chartEnd (B:=B) A T V x y) =
      chartEnd (B:=B) A P W (ρ.baseChange A x) (pullRestriction A T P g y) := by
  obtain ⟨z,rfl⟩ := (pullSections (B:=B) A T V).surjective y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add,LinearMap.add_apply,h₁,h₂]
  | tmul a f =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => simp only [map_add,h₁,h₂]
    | tmul b v =>
      rw [chartEnd_action,pullRestriction_tmul,pullRestriction_tmul,LinearMap.baseChange_tmul,
        chartEnd_action,compat]

#print axioms chartEnd_action
#print axioms pullRestriction_tmul
#print axioms pullRestriction_action
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
