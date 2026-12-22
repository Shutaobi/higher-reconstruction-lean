import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Flat.Tensor

/-!
# Products and finitely presented tensors in §6.1

The canonical comparison with an arbitrary product is proved by a
finite free presentation. Only the finite-index tensor equivalence
and the standard right exactness of tensors are taken from mathlib.
In the ideal criterion, the actual multiplication coordinates are
the componentwise inclusions of the ideal in the base ring.
-/

noncomputable section

namespace HigherReconstruction.CompletedBarProductTensor

universe u v w i

open scoped TensorProduct
open TensorProduct
open LinearMap

variable (R : Type u) [CommRing R]
variable (M : Type v) [AddCommGroup M] [Module R M]
variable {I : Type i} (N : I → Type w) [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]

/-- The genuine canonical tensor-to-product map. -/
def compare : M ⊗[R] (∀ j, N j) →ₗ[R] ∀ j, M ⊗[R] N j :=
  LinearMap.pi fun j => TensorProduct.map LinearMap.id (LinearMap.proj j)

@[simp] theorem compare_tmul (x : M) (y : ∀ j, N j) (j : I) :
    compare R M N (x ⊗ₜ[R] y) j = x ⊗ₜ[R] y j := rfl

variable {M}

theorem compare_natural {M' : Type*} [AddCommGroup M'] [Module R M']
    (f : M →ₗ[R] M') (z : M ⊗[R] (∀ j, N j)) (j : I) :
    compare R M' N (f.rTensor (∀ j, N j) z) j =
      f.rTensor (N j) (compare R M N z j) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add x y ih hx => simp only [map_add,Pi.add_apply,ih,hx]

/-- The only finite product interchange used in the argument is over
the finite basis of the free term, not over the arbitrary product index. -/
def finiteFreeLeft (n : ℕ) (X : Type*) [AddCommGroup X] [Module R X] :
    (Fin n → R) ⊗[R] X ≃ₗ[R] Fin n → X :=
  TensorProduct.comm R (Fin n → R) X ≪≫ₗ TensorProduct.piScalarRight R R X (Fin n)

@[simp] theorem finiteFreeLeft_tmul (n : ℕ) (X : Type*) [AddCommGroup X] [Module R X]
    (x : Fin n → R) (y : X) (a : Fin n) :
    finiteFreeLeft R n X (x ⊗ₜ[R] y) a = x a • y := by
  simp [finiteFreeLeft]

def swapIndex (n : ℕ) : (Fin n → ∀ j, N j) ≃ₗ[R] (∀ j, Fin n → N j) where
  toFun z j a := z a j
  invFun z a j := z j a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def compareFree (n : ℕ) :
    (Fin n → R) ⊗[R] (∀ j, N j) ≃ₗ[R] ∀ j, (Fin n → R) ⊗[R] N j :=
  finiteFreeLeft R n (∀ j, N j) ≪≫ₗ swapIndex R N n ≪≫ₗ
    LinearEquiv.piCongrRight (fun j => (finiteFreeLeft R n (N j)).symm)

theorem compareFree_tmul (n : ℕ) (x : Fin n → R) (y : ∀ j, N j) (j : I) :
    compareFree R N n (x ⊗ₜ[R] y) j = x ⊗ₜ[R] y j := by
  apply (finiteFreeLeft R n (N j)).injective
  funext a
  change (finiteFreeLeft R n (N j)) ((finiteFreeLeft R n (N j)).symm
    (fun a => finiteFreeLeft R n (∀ j, N j) (x ⊗ₜ[R] y) a j)) a = _
  simp [finiteFreeLeft_tmul]

theorem compareFree_eq (n : ℕ) (z : (Fin n → R) ⊗[R] (∀ j, N j)) :
    compareFree R N n z = compare R (Fin n → R) N z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => exact funext (compareFree_tmul R N n x y)
  | add x y ih hx => simp [ih,hx]

theorem compare_free_bijective (n : ℕ) : Function.Bijective (compare R (Fin n → R) N) := by
  have h : (compareFree R N n : _ → _) = compare R (Fin n → R) N := funext (compareFree_eq R N n)
  rw [← h]
  exact (compareFree R N n).bijective

/-- Explicit chase using a finite free presentation F₁ → F₀ → M.
It works for arbitrary products, even when the factors are different. -/
theorem compare_of_presentation {a b : ℕ}
    (f : (Fin a → R) →ₗ[R] (Fin b → R)) (g : (Fin b → R) →ₗ[R] M)
    (he : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Bijective (compare R M N) := by
  have h₀ := compare_free_bijective R N b
  have h₁ := compare_free_bijective R N a
  have ht := rTensor_exact (∀ j, N j) he hg
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro z hz
    obtain ⟨y,rfl⟩ := g.rTensor_surjective (∀ j, N j) hg z
    have hpieces : ∀ j, ∃ w, f.rTensor (N j) w = compare R (Fin b → R) N y j := by
      intro j
      have h := congrFun hz j
      rw [compare_natural] at h
      exact (rTensor_exact (N j) he hg _).mp h
    choose w hw using hpieces
    obtain ⟨u,hu⟩ := h₁.2 w
    have hy : f.rTensor (∀ j, N j) u = y := by
      apply h₀.1
      funext j
      rw [compare_natural,hu,hw]
    exact (ht y).mpr ⟨u,hy⟩
  · intro z
    have hpieces : ∀ j, ∃ w, g.rTensor (N j) w = z j := fun j => g.rTensor_surjective (N j) hg (z j)
    choose y hy using hpieces
    obtain ⟨u,hu⟩ := h₀.2 y
    refine ⟨g.rTensor (∀ j, N j) u,?_⟩
    funext j
    rw [compare_natural,hu,hy]

theorem compare_finitePresentation [Module.FinitePresentation R M] :
    Function.Bijective (compare R M N) := by
  obtain ⟨b,K,eqv,fg⟩ := Module.FinitePresentation.exists_fin R M
  obtain ⟨a,f,hf⟩ := (Submodule.fg_iff_exists_fin_linearMap R (Fin b → R)).mp fg
  let g : (Fin b → R) →ₗ[R] M := eqv.symm.toLinearMap.comp K.mkQ
  have hg : Function.Surjective g := eqv.symm.surjective.comp K.mkQ_surjective
  have he : Function.Exact f g := by
    rw [LinearMap.exact_iff]
    have hk : LinearMap.ker g = K := by
      rw [LinearMap.ker_comp,LinearEquiv.ker, Submodule.comap_bot,Submodule.ker_mkQ]
    rw [hk,hf]
  exact compare_of_presentation R N f g he hg

def equivOfFinitePresentation [Module.FinitePresentation R M] :
    M ⊗[R] (∀ j, N j) ≃ₗ[R] ∀ j, M ⊗[R] N j :=
  LinearEquiv.ofBijective (compare R M N) (compare_finitePresentation R N)

@[simp] theorem equiv_tmul [Module.FinitePresentation R M] (x : M) (y : ∀ j, N j) (j : I) :
    equivOfFinitePresentation R N (x ⊗ₜ[R] y) j = x ⊗ₜ[R] y j := rfl


section Scalars

variable (I : Type i)

/-- The map used both in (2578–2591) and (2595–2599), with the
right factor an arbitrary product of copies of R. -/
def scalarCompare : M ⊗[R] (I → R) →ₗ[R] I → M :=
  (LinearEquiv.piCongrRight (fun _ : I => TensorProduct.rid R M)).toLinearMap.comp
    (compare R M (fun _ : I => R))

@[simp] theorem scalarCompare_tmul (x : M) (r : I → R) (j : I) :
    scalarCompare R I (x ⊗ₜ[R] r) j = r j • x := rfl

def scalarEquiv [Module.FinitePresentation R M] :
    M ⊗[R] (I → R) ≃ₗ[R] I → M :=
  equivOfFinitePresentation R (fun _ : I => R) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ : I => TensorProduct.rid R M)

@[simp] theorem scalarEquiv_apply [Module.FinitePresentation R M] (x : M ⊗[R] (I → R)) :
    scalarEquiv R I x = scalarCompare R I x := rfl

theorem scalarCompare_natural {M' : Type*} [AddCommGroup M'] [Module R M']
    (f : M →ₗ[R] M') (z : M ⊗[R] (I → R)) (j : I) :
    scalarCompare R I (f.rTensor (I → R) z) j = f (scalarCompare R I z j) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => simp
  | add x y ih hx => simp only [map_add,Pi.add_apply,ih,hx]

/-- The ordinary tensor calculation for the order used in line 2597. -/
def scalarEquivLeft [Module.FinitePresentation R M] :
    (I → R) ⊗[R] M ≃ₗ[R] I → M :=
  TensorProduct.comm R (I → R) M ≪≫ₗ scalarEquiv R I

@[simp] theorem scalarEquivLeft_tmul [Module.FinitePresentation R M]
    (r : I → R) (x : M) (j : I) :
    scalarEquivLeft R I (r ⊗ₜ[R] x) j = r j • x := rfl

/-- Noetherian finite-module specialization with its instance supplied
from the base ring hypothesis, not required as an extra assumption. -/
def scalarEquivLeftOfFinite [IsNoetherianRing R] [Module.Finite R M] :
    (I → R) ⊗[R] M ≃ₗ[R] I → M :=
  letI := Module.finitePresentation_of_finite R M
  scalarEquivLeft R I

end Scalars

section Flat

variable [IsNoetherianRing R] (I : Type i)

/-- Under the scalar comparison, the actual ideal tensor inclusion is
injective because it is the pointwise map of the ideal into R. -/
theorem ideal_tensor_injective (J : Ideal R) : Function.Injective (J.subtype.rTensor (I → R)) := by
  letI : Module.Finite R J := Module.Finite.of_injective J.subtype J.subtype_injective
  letI : Module.FinitePresentation R J := Module.finitePresentation_of_finite R J
  intro x y h
  apply (scalarEquiv R I (M:=J)).injective
  funext j
  have hj := congrFun (congrArg (scalarCompare R I (M:=R)) h) j
  rw [scalarCompare_natural, scalarCompare_natural] at hj
  exact J.subtype_injective hj

/-- The completed right bar term has exactly this ordinary flat module
structure after choosing the product decomposition of its left factor. -/
theorem flat_product : Module.Flat R (I → R) :=
  Module.Flat.iff_rTensor_injective'.mpr (ideal_tensor_injective R I)

theorem flat_of_product_equiv {P : Type*} [AddCommGroup P] [Module R P]
    (e : P ≃ₗ[R] I → R) : Module.Flat R P := by
  letI := flat_product R I
  exact Module.Flat.of_linearEquiv e

end Flat

#print axioms compare_of_presentation
#print axioms compare_finitePresentation
#print axioms scalarEquivLeftOfFinite
#print axioms scalarCompare_natural
#print axioms ideal_tensor_injective
#print axioms flat_product
#print axioms flat_of_product_equiv

end HigherReconstruction.CompletedBarProductTensor
