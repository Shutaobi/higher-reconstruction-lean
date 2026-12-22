import HigherReconstruction.DiagonalIntegerSign

/-!
# Algebraic tensor of unbounded k-cochains

We totalize by the direct sum over (p,q) with p+q=n. No product
totalization and no adic completion is used on this side.
-/
namespace HigherReconstruction.DiagonalTensor
noncomputable section
open DiagonalTower DiagonalWeights
open scoped TensorProduct Classical
universe u v
variable {k : Type u} [Field k] (C D : Cochain.{u,v} k)

structure Place (n : ℤ) where
  p : ℤ
  q : ℤ
  sum : p+q=n

variable {n : ℤ}
def Place.l (i : Place n) : Place (n+1) := ⟨i.p+1,i.q,by have := i.sum; omega⟩
def Place.r (i : Place n) : Place (n+1) := ⟨i.p,i.q+1,by have := i.sum; omega⟩

abbrev cells (n : ℤ) (i : Place n) := C.X i.p ⊗[k] D.X i.q
abbrev space (n : ℤ) := DirectSum (Place n) (cells C D n)

def pure (i : Place n) : C.X i.p →ₗ[k] D.X i.q →ₗ[k] space C D n :=
  (TensorProduct.mk k (C.X i.p) (D.X i.q)).compr₂ (DirectSum.lof k (Place n) (cells C D n) i)

variable {E : Type v} [AddCommGroup E] [Module k E]

def lift (a : ∀ i : Place n, C.X i.p →ₗ[k] D.X i.q →ₗ[k] E) :
    space C D n →ₗ[k] E :=
  DirectSum.toModule k (Place n) _ (fun i => TensorProduct.lift (a i))

theorem lift_pure (a : ∀ i : Place n, C.X i.p →ₗ[k] D.X i.q →ₗ[k] E) (i : Place n)
    (x : C.X i.p) (y : D.X i.q) : lift C D a (pure C D i x y) = a i x y := by
  change lift C D a (DirectSum.lof k (Place n) (cells C D n) i (x ⊗ₜ[k] y)) = _
  rw [lift,DirectSum.toModule_lof,TensorProduct.lift.tmul]

theorem induction_space (P : space C D n → Prop) (x : space C D n)
    (zero : P 0) (basic : ∀ i a b, P (pure C D i a b))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  refine DirectSum.induction_on x zero ?_ add
  intro i y
  change P (DirectSum.lof k (Place n) (cells C D n) i y)
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero
  | tmul a b => exact basic i a b
  | add y z hy hz => rw [map_add]; exact add _ _ hy hz

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 100000 in
def diffCell (i : Place n) : C.X i.p →ₗ[k] D.X i.q →ₗ[k] space C D (n+1) :=
  { toFun x := {
      toFun y := pure C D i.l (C.d i.p x) y + twist i.p (pure C D i.r x (D.d i.q y))
      map_add' y z := by
        simp only [map_add]
        unfold twist
        split <;> abel
      map_smul' a y := by
        simp only [map_smul,smul_add,RingHom.id_apply]
        unfold twist
        split <;> simp }
    map_add' x z := LinearMap.ext fun y => by
      let z' (a : C.X i.p) := pure C D i.l (C.d i.p a) y + twist i.p (pure C D i.r a (D.d i.q y))
      change z' (x+z) = z' x + z' z
      simp only [z',map_add,LinearMap.add_apply]
      unfold twist
      split <;> abel
    map_smul' a x := LinearMap.ext fun y => by
      let z' (z : C.X i.p) := pure C D i.l (C.d i.p z) y + twist i.p (pure C D i.r z (D.d i.q y))
      change z' (a • x) = a • z' x
      simp only [z',map_smul,LinearMap.smul_apply,smul_add]
      unfold twist
      split <;> simp }

def diff (n : ℤ) : space C D n →ₗ[k] space C D (n+1) := lift C D (diffCell C D)

theorem diff_pure (i : Place n) (x : C.X i.p) (y : D.X i.q) :
    diff C D n (pure C D i x y) =
      pure C D i.l (C.d i.p x) y + twist i.p (pure C D i.r x (D.d i.q y)) := by
  rw [diff,lift_pure]
  rfl

theorem dd (n : ℤ) (x : space C D n) : diff C D (n+1) (diff C D n x) = 0 := by
  induction x using induction_space C D with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | basic i x y =>
    rw [diff_pure,map_add,twist_map,diff_pure,diff_pure]
    change pure C D i.l.l (C.d (i.p+1) (C.d i.p x)) y +
        twist (i.p+1) (pure C D i.l.r (C.d i.p x) (D.d i.q y)) +
      twist i.p (pure C D i.l.r (C.d i.p x) (D.d i.q y) +
        twist i.p (pure C D i.r.r x (D.d (i.q+1) (D.d i.q y)))) = 0
    rw [C.dd,D.dd,map_zero,LinearMap.zero_apply,map_zero,twist_succ]
    unfold twist
    split <;> simp

def total : Cochain.{u,v} k where
  X := space C D
  d := diff C D
  dd := dd C D

#print axioms lift_pure
#print axioms dd
#print axioms total
end
end HigherReconstruction.DiagonalTensor
