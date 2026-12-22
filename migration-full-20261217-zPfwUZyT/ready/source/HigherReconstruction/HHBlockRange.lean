import HigherReconstruction.HHBlockCentral

/-!
# One finite k-space simultaneously represents all actions on simples

Every element of the enveloping algebra can be replaced by a tensor
of first jets, *uniformly* in its action on finite-dimensional simple
bimodules. No continuity of a module action on R is assumed.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Block
open Module MulOpposite
open scoped TensorProduct Pointwise

universe u
variable {k C R B : Type u} [Field k] [CommRing C] [Algebra k C]
  [Ring R] [Algebra k R] [Algebra C R] [IsScalarTower k C R]
  [Ring B] [Algebra k B]
  (I : Ideal C) (hI : I ≤ Ideal.jacobson ⊥) (eig : EigenInput k)


variable {V : Type u} [AddCommGroup V] [Module k V] [Module (Env k R) V]
  [IsScalarTower k (Env k R) V] [FiniteDimensional k V] [IsSimpleModule (Env k R) V]

include hI eig in
theorem kills_left {a : R} (ha : a ∈ power k R I 1) (v : V) :
    leftIncl k R a • v = 0 := by
  change a ∈ I ^ 1 • (⊤ : Submodule C R) at ha
  rw [pow_one] at ha
  refine Submodule.smul_induction_on ha ?_ ?_
  · intro c hc x _
    rw [Algebra.smul_def,map_mul,mul_smul]
    exact kills I hI eig (left k R C) left_commutes hc _
  · intro x y hx hy
    rw [map_add,add_smul,hx,hy,add_zero]

include hI eig in
theorem kills_right {a : R} (ha : a ∈ power k R I 1) (v : V) :
    rightIncl k R (op a) • v = 0 := by
  change a ∈ I ^ 1 • (⊤ : Submodule C R) at ha
  rw [pow_one] at ha
  refine Submodule.smul_induction_on ha ?_ ?_
  · intro c hc x _
    rw [Algebra.smul_def,Algebra.commutes,op_mul,map_mul,mul_smul]
    exact kills I hI eig (right k R C) right_commutes hc _
  · intro x y hx hy
    rw [op_add,map_add,add_smul,hx,hy,add_zero]

variable (s : Jet k R I 1 →ₗ[k] R)
  (hs : (reduce k R I 1).comp s = LinearMap.id)

include hs in
theorem difference (a : R) : s (reduce k R I 1 a) - a ∈ power k R I 1 := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change reduce k R I 1 (s (reduce k R I 1 a) - a) = 0
  rw [map_sub,← LinearMap.comp_apply,hs,LinearMap.id_apply,sub_self]

include hs hI eig in
theorem reduce_left (a : R) (v : V) :
    leftIncl k R (s (reduce k R I 1 a)) • v = leftIncl k R a • v := by
  have h := kills_left I hI eig (difference I s hs a) v
  rwa [map_sub,sub_smul,sub_eq_zero] at h

include hs hI eig in
theorem reduce_right (a : R) (v : V) :
    rightIncl k R (op (s (reduce k R I 1 a))) • v = rightIncl k R (op a) • v := by
  have h := kills_right I hI eig (difference I s hs a) v
  rwa [op_sub,map_sub,sub_smul,sub_eq_zero] at h

abbrev Box (k R : Type u) [Field k] [Ring R] [Algebra k R] [Algebra k C] [Algebra C R]
    [IsScalarTower k C R] (I : Ideal C) := Jet k R I 1 ⊗[k] Jet k R I 1

def box : Box k R I →ₗ[k] Env k R :=
  TensorProduct.map s ((opLinearEquiv k).toLinearMap.comp s)

omit [Module k V] [IsScalarTower k (Env k R) V] [FiniteDimensional k V] [IsSimpleModule (Env k R) V] in
theorem pure_action (a b : R) (v : V) :
    (a ⊗ₜ[k] op b) • v = leftIncl k R a • (rightIncl k R (op b) • v) := by
  change _ = (a ⊗ₜ[k] (1:Rᵐᵒᵖ)) • (((1:R) ⊗ₜ[k] op b) • v)
  rw [← mul_smul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

include hs hI eig in
theorem covers (x : Env k R) :
    ∃ y : Box k R I, ∀ (W : Type u) [AddCommGroup W] [Module k W] [Module (Env k R) W]
      [IsScalarTower k (Env k R) W] [FiniteDimensional k W] [IsSimpleModule (Env k R) W]
      (v : W), box I s y • v = x • v := by
  induction x using TensorProduct.induction_on with
  | zero =>
    refine ⟨0,?_⟩
    intros
    rw [map_zero]
  | tmul a b =>
    refine ⟨reduce k R I 1 a ⊗ₜ[k] reduce k R I 1 b.unop,?_⟩
    intro W _ _ _ _ _ _ v
    rw [box,TensorProduct.map_tmul,LinearMap.comp_apply]
    change (s (reduce k R I 1 a) ⊗ₜ[k] op (s (reduce k R I 1 b.unop))) • v =
      (a ⊗ₜ[k] op b.unop) • v
    rw [pure_action,pure_action,reduce_left I hI eig s hs,reduce_right I hI eig s hs]
  | add x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨w,hw⟩ := hy
    refine ⟨u+w,?_⟩
    intro W _ _ _ _ _ _ v
    rw [map_add,add_smul,add_smul,hu W,hw W]

end HigherReconstruction.HHPrimitive.Block
