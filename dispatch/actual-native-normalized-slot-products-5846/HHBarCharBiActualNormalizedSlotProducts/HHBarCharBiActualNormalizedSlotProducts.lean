import HigherReconstruction.HHBarCharBiActualAbsoluteSlotsBalance

/-! Actual ordered enveloping-cell products for the normalized outside
letters of the original two-ended bar. The second factor is opposite;
both inserted outside generators use the existing enveloping multiplication. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open DiagonalDGA DiagonalTower DiagonalTensor DiagonalOrdinary DiagonalWeights
  FormalDiagonalHessian

universe u v
variable {k : Type u} [Field k] {I : Type v} [Fintype I]
variable {A : DiagonalDGA.Algebra.{u,max u v} k}

def actualNormalizedSlotTensor {t r d : ℤ} (h : t+r=d) (c : A.c.X t) (a : A.c.X r) :
    (total A.c A.c).X d :=
  DiagonalTensor.pure A.c A.c ⟨t,r,h⟩ c a

private theorem normalizedSlotTensor_reindex {t r t' r' d : ℤ}
    (ht : t=t') (hr : r=r') (h : t+r=d) (h' : t'+r'=d)
    (c : A.c.X t) (a : A.c.X r) (c' : A.c.X t') (a' : A.c.X r')
    (hc : (ht ▸ c)=c') (ha : (hr ▸ a)=a') :
    actualNormalizedSlotTensor h c a = actualNormalizedSlotTensor h' c' a' := by
  subst t'
  subst r'
  have hc' : c=c' := hc
  have ha' : a=a' := ha
  cases hc'
  cases ha'
  rfl

private theorem normalizedOutsideMul_reindex {p q r : ℤ} (e : p+q=r)
    (x : A.c.X p) (y : A.c.X q) :
    (e ▸ A.m rfl x y : A.c.X r) = A.m e x y := by
  cases e
  rfl

variable {b : I → P k I} (α : Morphism (RingHom.id k) A (ordinaryAlgebra b))
variable (hi : ∀ n, Function.Injective (α.f.app n))

theorem actualNormalizedSlotTensor_mul_right {t r d u q : ℤ}
    (h : t+r=d) (e : d+u=q) (c : A.c.X t) (a : A.c.X r) (x : A.c.X u) :
    (enveloped α hi).m e (actualNormalizedSlotTensor h c a) (actualAbsoluteRightSlot x) =
      twist (r*u) (actualNormalizedSlotTensor (show (t+u)+r=q by omega) (A.m rfl c x) a) := by
  change (enveloped α hi).m e (DiagonalTensor.pure A.c A.c ⟨t,r,h⟩ c a)
    (DiagonalTensor.pure A.c A.c ⟨u,0,add_zero u⟩ x A.u) = _
  rw [enveloped_mul α hi]
  refine congrArg (twist (r*u)) ?_
  exact normalizedSlotTensor_reindex (A:=A) rfl (zero_add r) _ _
    (A.m rfl c x) (A.m rfl A.u a) (A.m rfl c x) a rfl
    ((normalizedOutsideMul_reindex (zero_add r) A.u a).trans (A.unit a).1)

theorem actualNormalizedSlotTensor_mul_left {t r d u q : ℤ}
    (h : t+r=d) (e : d+u=q) (c : A.c.X t) (a : A.c.X r) (y : A.c.X u) :
    (enveloped α hi).m e (actualNormalizedSlotTensor h c a) (actualAbsoluteLeftSlot y) =
      twist (r*u) (actualNormalizedSlotTensor (show t+(u+r)=q by omega) c (A.m rfl y a)) := by
  change (enveloped α hi).m e (DiagonalTensor.pure A.c A.c ⟨t,r,h⟩ c a)
    (DiagonalTensor.pure A.c A.c ⟨0,u,zero_add u⟩ A.u y) = _
  rw [enveloped_mul α hi]
  refine congrArg (twist (r*u)) ?_
  exact normalizedSlotTensor_reindex (A:=A) (add_zero t) rfl _ _
    (A.m rfl c A.u) (A.m rfl y a) c (A.m rfl y a)
    ((normalizedOutsideMul_reindex (add_zero t) c A.u).trans (A.unit c).2) rfl

#print axioms actualNormalizedSlotTensor_mul_right
#print axioms actualNormalizedSlotTensor_mul_left
end HigherReconstruction.Characteristic.DiagonalBar
