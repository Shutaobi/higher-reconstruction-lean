import HigherReconstruction.PeifferThrough

/-! # H⁰ of the actual endomorphism quotient as stable End(M)

The comparison sends the class of u on M to the class of the block
diag(0,u) on T⊕M. It is multiplicative in this order; the inverse
reads the lower-right block modulo maps through finite free modules.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {T M : Type u} [CommRing T] [AddCommGroup M] [Module T M]

namespace Standard
variable (T M)

def C : Corner T (T × M) :=
  ⟨LinearMap.fst T T M, LinearMap.inl T T M, fun _ => rfl⟩

variable {T M}

def clip (z : Module.End T (T × M)) : Module.End T M :=
  (LinearMap.snd T T M).comp (z.comp (LinearMap.inr T T M))

def push (z : Module.End T M) : Module.End T (T × M) :=
  (LinearMap.inr T T M).comp (z.comp (LinearMap.snd T T M))

theorem push_apply (z : Module.End T M) (v : T × M) : push z v = (0,z v.2) := rfl

theorem clip_push (z : Module.End T M) : clip (push z) = z := rfl

theorem push_one : push (1 : Module.End T M) = 1 - (C T M).e := by
  apply LinearMap.ext; rintro ⟨t,x⟩; apply Prod.ext
  · change (0:T) = t-t
    exact (sub_self t).symm
  · change x = x-0
    exact (sub_zero x).symm

theorem push_clip (z : Module.End T (T × M)) :
    push (clip z) = push 1 * z * push 1 := rfl

theorem push_mul (x y : Module.End T M) :
    push (x*y) = push x * push y := rfl

theorem push_add (x y : Module.End T M) :
    push (x+y) = push x + push y := by
  apply LinearMap.ext; rintro ⟨t,z⟩; apply Prod.ext
  · exact (add_zero (0:T)).symm
  · rfl

theorem clip_add (x y : Module.End T (T × M)) :
    clip (x+y) = clip x + clip y := rfl

variable {k : Type u} [Field k] [Algebra k T] [Module k M] [IsScalarTower k T M]

def pushLinear (k : Type u) [Field k] [Algebra k T] [Module k M] [IsScalarTower k T M] : Module.End T M →ₗ[k] Module.End T (T × M) where
  toFun := push
  map_add' := push_add
  map_smul' a x := by
    apply LinearMap.ext; rintro ⟨t,z⟩; apply Prod.ext
    · exact (smul_zero a : a • (0:T) = 0).symm
    · rfl

variable {A : Type u} [Ring A] [Algebra k A]
  (q : Module.End T (T × M) →ₐ[k] A) (h : BalancedModel.QuotientBy q (C T M).e)
include h

theorem q_push_one : q (push 1) = 1 := by
  rw [push_one,map_sub,map_one,h.kills,sub_zero]

def toA (h : BalancedModel.QuotientBy q (C T M).e) : Module.End T M →ₐ[k] A :=
  AlgHom.ofLinearMap ((q).toLinearMap.comp (pushLinear k))
    (q_push_one q h) (fun x y => by
      change q (push (x*y)) = _
      rw [push_mul,map_mul]
      rfl)

theorem toA_push (z : Module.End T M) : toA q h z = q (push z) := rfl

theorem toA_clip (z : Module.End T (T × M)) :
    toA q h (clip z) = q z := by
  rw [toA_push,push_clip,map_mul,map_mul,q_push_one q h,mul_one,one_mul]

theorem onto : Function.Surjective (toA q h) := by
  intro y
  obtain ⟨z,rfl⟩ := h.onto y
  exact ⟨clip z,toA_clip q h z⟩

omit h in
theorem cut_corner (a b : Module.End T (T × M)) :
    Through (clip (a * (C T M).e * b)) := by
  let f := (LinearMap.fst T T M).comp (b.comp (LinearMap.inr T T M))
  let v := (a (1,0)).2
  refine Through.oneTerm _ f v (fun x => ?_)
  change (a (f x,0)).2 = f x • (a (1,0)).2
  rw [show (f x,(0:M)) = f x • ((1 : T),(0:M)) from
    Prod.ext (mul_one (f x)).symm (smul_zero (f x)).symm, map_smul]
  rfl

theorem kernel_through (z : Module.End T (T × M)) (hz : q z = 0) :
    Through (clip z) := by
  exact h.sums (fun x => Through (clip x))
    Through.zero cut_corner (fun _ _ => Through.add) z hz

theorem toA_kills (f : M →ₗ[T] T) (w : M) : toA q h (f.smulRight w) = 0 := by
  let l : Module.End T (T × M) := (LinearMap.fst T T M).smulRight (0,w)
  let r : Module.End T (T × M) := (LinearMap.inl T T M).comp (f.comp (LinearMap.snd T T M))
  have e : push (f.smulRight w) = l * (C T M).e * r := by
    apply LinearMap.ext; rintro ⟨t,x⟩; apply Prod.ext
    · exact (smul_zero (f x) : f x • (0:T) = 0).symm
    · rfl
  rw [toA_push,e,map_mul,map_mul,h.kills,mul_zero,zero_mul]

theorem toA_zero (z : Module.End T M) : toA q h z = 0 ↔ z ∈ freeIdeal T M := by
  constructor
  · exact fun hz => kernel_through q h (push z) hz
  · rintro ⟨ι,_,f,w,hv⟩
    have e : z = ∑ i, (f i).smulRight (w i) := by
      ext x
      rw [LinearMap.sum_apply]
      exact (hv x).symm
    rw [e,map_sum]
    exact Finset.sum_eq_zero fun i _ => toA_kills q h _ _

theorem kernel_iff (z : Module.End T M) : toA q h z = 0 ↔ ViaFree z :=
  (toA_zero q h z).trans (through_iff z)

def iso (h : BalancedModel.QuotientBy q (C T M).e) : Stable T M ≃ₐ[k] A := by
  let L := Ideal.Quotient.liftₐ (freeIdeal T M) (toA q h)
    (fun x => (toA_zero q h x).mpr)
  refine AlgEquiv.ofBijective L ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((toA_zero q h a).mp hx)
  · intro y
    obtain ⟨a,rfl⟩ := onto q h y
    exact ⟨Ideal.Quotient.mk _ a,rfl⟩

theorem iso_mk (z : Module.End T M) :
    iso q h (Ideal.Quotient.mk (freeIdeal T M) z) = q (push z) := rfl

theorem iso_inv (z : Module.End T (T × M)) :
    (iso q h).symm (q z) = Ideal.Quotient.mk (freeIdeal T M) (clip z) :=
  (iso q h).symm_apply_eq.mpr (toA_clip q h z).symm

#print axioms kernel_iff
#print axioms iso
#print axioms iso_inv
end Standard
end HigherReconstruction.FiniteQuotient

