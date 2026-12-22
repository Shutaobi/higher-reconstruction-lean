import Mathlib.LinearAlgebra.PiTensorProduct
import Mathlib.LinearAlgebra.Multilinear.Curry
import HigherReconstruction.HRFormsRows

/-! Convert grouped rows to actual multilinear maps on interlaced Lie/form
tensors. The universal property is proved by peeling a tensor slot at a time;
no choice of basis or decomposition is used in the evaluation lemma. -/
noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
variable {k : Type} [Field k] {r : ℕ} {V U : Fin r → Type}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommMonoid (U i)] [∀ i, Module k (U i)]
  {C D : Type} [AddCommMonoid C] [Module k C] [AddCommMonoid D] [Module k D]
set_option maxHeartbeats 1100000

abbrev InterSlots (k : Type) [Field k] (V U : Fin r → Type)
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommMonoid (U i)] [∀ i, Module k (U i)] (i : Fin r) :=
  V i ⊗[k] U i

theorem extSlots {f g : MultilinearMap k (InterSlots k V U) C}
    (h : ∀ (v : ∀ i, V i) (u : ∀ i, U i), f (fun i => v i ⊗ₜ[k] u i) =
      g (fun i => v i ⊗ₜ[k] u i)) : f = g := by
  induction r with
  | zero =>
    apply MultilinearMap.ext
    intro x
    have e : x = fun i => (0 : V i) ⊗ₜ[k] (0 : U i) := Subsingleton.elim _ _
    rw [e]; exact h _ _
  | succ r ih =>
    apply (multilinearCurryLeftEquiv k (InterSlots k V U) C).injective
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]
    | tmul x a =>
      apply ih (V:=fun i => V i.succ) (U:=fun i => U i.succ)
      intro v u
      change f (Fin.cons (x ⊗ₜ[k] a) (fun i => v i ⊗ₜ[k] u i)) =
        g (Fin.cons (x ⊗ₜ[k] a) (fun i => v i ⊗ₜ[k] u i))
      have e : Fin.cons (α:=InterSlots k V U) (x ⊗ₜ[k] a) (fun i => v i ⊗ₜ[k] u i) =
          fun i => Fin.cons (α:=V) x v i ⊗ₜ[k] Fin.cons (α:=U) a u i := by
        funext i; cases i using Fin.cases <;> simp
      rw [e]; exact h _ _

theorem interlaceExists (f : MultilinearMap k V C) (g : MultilinearMap k U D) :
    ∃ j : MultilinearMap k (InterSlots k V U) (C ⊗[k] D),
      ∀ (v : ∀ i, V i) (u : ∀ i, U i), j (fun i => v i ⊗ₜ[k] u i) = f v ⊗ₜ[k] g u := by
  induction r with
  | zero =>
    refine ⟨MultilinearMap.constOfIsEmpty k _ (f 0 ⊗ₜ[k] g 0),fun v u => ?_⟩
    rw [Subsingleton.elim v 0,Subsingleton.elim u 0]
    rfl
  | succ r ih =>
    let X := fun i : Fin r => V i.succ
    let Y := fun i : Fin r => U i.succ
    choose j hj using (fun x a => ih (V:=X) (U:=Y) (f.curryLeft x) (g.curryLeft a))
    let H : V 0 →ₗ[k] U 0 →ₗ[k] MultilinearMap k (InterSlots k X Y) (C ⊗[k] D) :=
      { toFun := fun x =>
          { toFun := j x
            map_add' := fun a b => by
              apply extSlots; intro v u
              rw [MultilinearMap.add_apply,hj,hj,hj,map_add,MultilinearMap.add_apply,
                TensorProduct.tmul_add]
            map_smul' := fun l a => by
              apply extSlots; intro v u
              rw [MultilinearMap.smul_apply,hj,hj,map_smul,MultilinearMap.smul_apply,
                TensorProduct.tmul_smul]
              rfl }
        map_add' := fun x y => by
          apply LinearMap.ext; intro a
          change j (x+y) a = j x a + j y a
          apply extSlots; intro v u
          rw [MultilinearMap.add_apply,hj,hj,hj,map_add,MultilinearMap.add_apply,
            TensorProduct.add_tmul]
        map_smul' := fun l x => by
          apply LinearMap.ext; intro a
          change j (l • x) a = l • j x a
          apply extSlots; intro v u
          rw [MultilinearMap.smul_apply,hj,hj,map_smul,MultilinearMap.smul_apply,
            TensorProduct.smul_tmul'] }
    refine ⟨LinearMap.uncurryLeft (M:=InterSlots k V U) (TensorProduct.lift H),fun v u => ?_⟩
    rw [LinearMap.uncurryLeft_apply,TensorProduct.lift.tmul]
    change j (v 0) (u 0) (fun i => v i.succ ⊗ₜ[k] u i.succ) = _
    refine (hj (v 0) (u 0) (Fin.tail v) (Fin.tail u)).trans ?_
    rw [MultilinearMap.curryLeft_apply,MultilinearMap.curryLeft_apply,Fin.cons_self_tail,Fin.cons_self_tail]

def regroup (k : Type) [Field k] (V U : Fin r → Type)
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommMonoid (U i)] [∀ i, Module k (U i)] :
    MultilinearMap k (InterSlots k V U) ((⨂[k] i, V i) ⊗[k] (⨂[k] i, U i)) :=
  (interlaceExists (V:=V) (U:=U) (PiTensorProduct.tprod k) (PiTensorProduct.tprod k)).choose

theorem regroup_pure (v : ∀ i, V i) (u : ∀ i, U i) :
    regroup k V U (fun i => v i ⊗ₜ[k] u i) =
      PiTensorProduct.tprod k v ⊗ₜ[k] PiTensorProduct.tprod k u :=
  (interlaceExists (V:=V) (U:=U) (PiTensorProduct.tprod k) (PiTensorProduct.tprod k)).choose_spec v u

#print axioms extSlots
#print axioms interlaceExists
#print axioms regroup_pure
end HigherReconstruction.HRForms
end

/-! Coherent tensors at all weight cuts. Each cut is algebraic; no bound
on polynomial degree is imposed uniformly in the level. -/
noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
variable {k : Type} [Field k] {r m l n : ℕ}
variable (G : ℕ → Type) [∀ j, AddCommGroup (G j)] [∀ j, Module k (G j)]
  (down : ∀ i j, i ≤ j → G j →ₗ[k] G i)
variable {U V Z : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup Z] [Module k Z]
set_option maxHeartbeats 800000

def coherent (U : Type) [AddCommGroup U] [Module k U] :
    Submodule k ((m : ℕ) → G m ⊗[k] U) where
  carrier := {x | ∀ i j (h : i ≤ j), (down i j h).rTensor U (x j) = x i}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := by
    intro x y hx hy i j h
    rw [Pi.add_apply,Pi.add_apply,map_add,hx i j h,hy i j h]
  smul_mem' := by
    intro a x hx i j h
    rw [Pi.smul_apply,Pi.smul_apply,map_smul,hx i j h]

def project (m : ℕ) : coherent G down U →ₗ[k] G m ⊗[k] U :=
  (LinearMap.proj m).comp (coherent G down U).subtype

theorem lr_comm (f : U →ₗ[k] V) (i j : ℕ) (h : i ≤ j) (x : G j ⊗[k] U) :
    (down i j h).rTensor V (f.lTensor (G j) x) = f.lTensor (G i) ((down i j h).rTensor U x) := by
  induction x with
  | zero => simp
  | tmul => rfl
  | add _ _ hx hy => simp only [map_add,hx,hy]

def changeForm (f : U →ₗ[k] V) : coherent G down U →ₗ[k] coherent G down V where
  toFun x := ⟨fun j => f.lTensor (G j) (x.val j),fun i j h => by
    rw [lr_comm G down f i j h,x.property i j h]⟩
  map_add' x y := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' a x := Subtype.ext (funext fun j => map_smul (f.lTensor (G j)) a (x.val j))

theorem changeForm_at (f : U →ₗ[k] V) (x : coherent G down U) (m : ℕ) :
    (changeForm G down f x).val m = f.lTensor (G m) (x.val m) := rfl

theorem changeForm_id (x : coherent G down U) : changeForm G down LinearMap.id x = x := by
  apply Subtype.ext; funext i
  rw [changeForm_at]
  simp

theorem changeForm_comp (f : U →ₗ[k] V) (g : V →ₗ[k] Z) (x : coherent G down U) :
    changeForm G down g (changeForm G down f x) = changeForm G down (g.comp f) x := by
  apply Subtype.ext; funext i
  rw [changeForm_at,changeForm_at,changeForm_at]
  generalize (x.val i) = z
  induction z with
  | zero => simp
  | tmul => rfl
  | add _ _ ha hb => simp only [map_add,ha,hb]

theorem changeForm_pull (θ : Fin (m+1) → Fin (n+1)) (φ : Fin (l+1) → Fin (m+1))
    (x : coherent G down (Forms k n)) :
    changeForm G down (pull k φ).toLinearMap (changeForm G down (pull k θ).toLinearMap x) =
    changeForm G down (pull k (θ ∘ φ)).toLinearMap x := by
  rw [changeForm_comp,← pull_comp]; rfl

theorem changeForm_d (θ : Fin (m+1) → Fin (n+1)) (x : coherent G down (Forms k n)) :
    changeForm G down (pull k θ).toLinearMap (changeForm G down (d k n) x) =
    changeForm G down (d k m) (changeForm G down (pull k θ).toLinearMap x) := by
  rw [changeForm_comp,changeForm_comp]
  exact congrArg (fun f => changeForm G down f x) (LinearMap.ext (pull_d k θ))

#print axioms changeForm_at
#print axioms changeForm_id
#print axioms changeForm_comp
#print axioms changeForm_pull
#print axioms changeForm_d
end HigherReconstruction.HRForms
end
