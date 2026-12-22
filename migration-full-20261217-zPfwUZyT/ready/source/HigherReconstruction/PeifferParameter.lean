import HigherReconstruction.PeifferSemiLocal
import HigherReconstruction.PeifferResidueFinite

/-! # The intrinsic quotient by the largest finite-dimensional ideal
A quotient finite free over k[[t]] with finite-dimensional kernel already
has the universal kernel in §5.2. Neither the maximality nor a descent of
φ to the quotient is assumed. In particular no compatibility of φ with
the two chosen parameters is needed. -/
noncomputable section
namespace HigherReconstruction.ResidueDual
open scoped TensorProduct
universe u
variable {k R : Type u} [Field k] [Ring R] [Algebra (O k) R]


variable {A B S : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Algebra k R] [IsScalarTower k (O k) R] [Ring S] [Algebra (O k) S] [Algebra k S]
  [IsScalarTower k (O k) S]


structure Parameter (k A R : Type u) [Field k] [Ring A] [Algebra k A]
    [Ring R] [Algebra (O k) R] [Algebra k R] [IsScalarTower k (O k) R] where
  q : A →ₐ[k] R
  onto : Function.Surjective q
  small : Module.Finite k (LinearMap.ker q.toLinearMap)
  g : O k →+* A
  scalar : ∀ o, q (g o) = algebraMap (O k) R o
  I : Type u
  [finite : Fintype I]
  basis : Module.Basis I (O k) R

attribute [instance] Parameter.finite

namespace Parameter

open PowerSeries

theorem independent (k : Type u) [Field k] (n : ℕ) :
    LinearIndependent k (fun i : Fin n => (X : O k)^i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro f h i
  have e := congrArg (coeff i.val) h
  simp only [map_sum,map_smul,coeff_X_pow,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Fin.val_inj,Finset.sum_ite_eq,Finset.mem_univ,if_true,map_zero] at e
  exact e

theorem infinite (k : Type u) [Field k] : ¬ Module.Finite k (O k) := by
  intro h
  have e := (independent k (Module.finrank k (O k)+1)).fintype_card_le_finrank
  rw [Fintype.card_fin] at e
  exact Nat.not_succ_le_self _ e

theorem kill_finite {ι : Type u} (b : Module.Basis ι (O k) R)
    (q : A →ₐ[k] R) (onto : Function.Surjective q)
    (V : Submodule k A) [Module.Finite k V]
    (stable : ∀ a x, x ∈ V → a*x ∈ V)
    (x : A) (hx : x ∈ V) : q x = 0 := by
  by_contra ne
  have coord : ∃ i, b.repr (q x) i ≠ 0 := by
    by_contra! e
    exact ne (b.repr.injective (by rw [map_zero]; exact Finsupp.ext e))
  obtain ⟨i,hi⟩ := coord
  let l : O k →ₗ[k] R := (LinearMap.toSpanSingleton (O k) R (q x)).restrictScalars k
  let T := V.map q.toLinearMap
  have mem (o : O k) : l o ∈ T := by
    obtain ⟨a,ha⟩ := onto (algebraMap (O k) R o)
    refine ⟨a*x,stable _ _ hx,?_⟩
    change q (a*x) = o • q x
    rw [map_mul,ha,Algebra.smul_def]
  let m := l.codRestrict T mem
  have inj : Function.Injective m := by
    intro s t eq
    have h : s • q x = t • q x := congrArg (fun z : T => z.val) eq
    have e := congrArg (fun z => b.repr z i) h
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul] at e
    exact mul_right_cancel₀ hi e
  exact infinite k (Module.Finite.of_injective m inj)

variable (p : Parameter k A R) (r : Parameter k B S) (φ : A ≃ₐ[k] B)

theorem largest (V : Submodule k A) [Module.Finite k V]
    (stable : ∀ a x, x ∈ V → a*x ∈ V) :
    V ≤ LinearMap.ker p.q.toLinearMap :=
  fun x hx => kill_finite p.basis p.q p.onto V stable x hx

theorem descends (x : A) (hx : p.q x = 0) : r.q (φ x) = 0 := by
  letI := p.small
  exact kill_finite r.basis (r.q.comp φ.toAlgHom) (r.onto.comp φ.surjective)
    (LinearMap.ker p.q.toLinearMap)
    (fun a y hy => show p.q (a*y) = 0 by rw [map_mul,show p.q y = 0 from hy,mul_zero])
    x hx

theorem respects {x y : A} (e : p.q x = p.q y) : r.q (φ x) = r.q (φ y) := by
  have h := p.descends r φ (x-y) (by rw [map_sub,e,sub_self])
  rw [map_sub,map_sub,sub_eq_zero] at h
  exact h

def transfer (x : R) : S := r.q (φ (Function.surjInv p.onto x))

theorem transfer_q (x : A) : p.transfer r φ (p.q x) = r.q (φ x) :=
  p.respects r φ (Function.surjInv_eq p.onto (p.q x))

def bar : R ≃ₐ[k] S where
  toFun := p.transfer r φ
  invFun := r.transfer p φ.symm
  left_inv := by
    intro x
    obtain ⟨a,rfl⟩ := p.onto x
    rw [transfer_q,transfer_q,AlgEquiv.symm_apply_apply]
  right_inv := by
    intro x
    obtain ⟨a,rfl⟩ := r.onto x
    rw [transfer_q,transfer_q,AlgEquiv.apply_symm_apply]
  map_mul' := by
    intro x y
    obtain ⟨a,rfl⟩ := p.onto x
    obtain ⟨b,rfl⟩ := p.onto y
    rw [← map_mul,transfer_q,map_mul,map_mul,transfer_q,transfer_q]
  map_add' := by
    intro x y
    obtain ⟨a,rfl⟩ := p.onto x
    obtain ⟨b,rfl⟩ := p.onto y
    rw [← map_add,transfer_q,map_add,map_add,transfer_q,transfer_q]
  commutes' := by
    intro c
    rw [← p.q.commutes c,transfer_q,φ.commutes,r.q.commutes]

theorem bar_q (x : A) : p.bar r φ (p.q x) = r.q (φ x) := p.transfer_q r φ x

def centre : Subring.center R ≃+* Subring.center S :=
  Subring.centerCongr (p.bar r φ).toRingEquiv

#print axioms kill_finite
#print axioms descends
#print axioms bar
#print axioms centre
end Parameter
end HigherReconstruction.ResidueDual

