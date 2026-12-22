import HigherReconstruction.PDSuspended

/-!
# Reassociation and the signed tensor with an intervening h

On test vectors write j(A,B) for A⊗h⊗B. Its grading labels the
dual cohomological degrees. The differential is d⊗1 − sign⊗d.
Reassociation below is only a linear operation, with the signs of
the intervening degree −1 copies kept in each formula explicitly.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {X Y T : Type u}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

variable {D : Discrete k X} {E : Discrete k Y} {L : Discrete k T}

def nest (x : V) : W ⊗[k] Z →ₗ[k] (V ⊗[k] W) ⊗[k] Z :=
  (TensorProduct.assoc k V W Z).symm.toLinearMap.comp (TensorProduct.mk k _ _ x)

theorem nest_pure (x : V) (y : W) (z : Z) :
    nest x (y ⊗ₜ[k] z) = (x⊗ₜ[k]y)⊗ₜ[k]z := by
  rw [nest,LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.mk_apply,
    TensorProduct.assoc_symm_tmul]

theorem nest_neg (x : V) (u : W ⊗[k] Z) : nest (-x) u = -nest x u := by
  simp only [nest,LinearMap.comp_apply,map_neg,LinearMap.neg_apply]

def nest3 (x : V) : (W ⊗[k] Z) ⊗[k] X →ₗ[k] ((V ⊗[k] W) ⊗[k] Z) ⊗[k] X :=
  TensorProduct.map (nest x) LinearMap.id

theorem nest3_pure (x : V) (u : W ⊗[k] Z) (z : X) :
    nest3 x (u⊗ₜ[k]z) = nest x u ⊗ₜ[k] z := by
  rw [nest3, TensorProduct.map_tmul,LinearMap.id_apply]

theorem nest3_nested (x : V) (y : W) (u : Z ⊗[k] X) :
    nest3 x (nest y u) = nest (x⊗ₜ[k]y) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul z t => rw [nest_pure,nest3_pure,nest_pure,nest_pure]

theorem nest_map (f : V →ₗ[k] X) (g : W →ₗ[k] Y) (h : Z →ₗ[k] T)
    (x : V) (u : W ⊗[k] Z) :
    TensorProduct.map (TensorProduct.map f g) h (nest x u) =
      nest (f x) (TensorProduct.map g h u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul z t => simp only [nest_pure,TensorProduct.map_tmul]

namespace Discrete
variable (A : Discrete k V) (B : Discrete k W) (C : Discrete k Z)

abbrev join := A.appendH.tensor B

theorem join_d (x : V) (y : W) :
    (A.join B).d (x⊗ₜ[k]y) = A.d x ⊗ₜ[k] y - A.sign x ⊗ₜ[k] B.d y := by
  rw [join,tensor_d,A.sign_append,TensorProduct.neg_tmul,sub_eq_add_neg]
  rfl

theorem join_sign (x : V) (y : W) :
    (A.join B).sign (x⊗ₜ[k]y) = -(A.sign x ⊗ₜ[k] B.sign y) := by
  rw [join,tensor_sign,A.sign_append,TensorProduct.neg_tmul]

theorem nested_d (x : V) (u : W ⊗[k] Z) :
    ((A.join B).join C).d (nest x u) =
      nest (A.d x) u - nest (A.sign x) ((B.join C).d u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add,hu,hv]
    abel
  | tmul y z =>
    simp only [nest_pure,join_d,join_sign,TensorProduct.sub_tmul,TensorProduct.neg_tmul,
      map_sub]
    abel

theorem join_mem {i j : ℤ} {x : V} {y : W} (hx : x∈A.C i) (hy : y∈B.C j) :
    x⊗ₜ[k]y ∈ (A.join B).C (i-1+j) :=
  A.appendH.tensor_mem B (m:=i-1) (by change x∈A.C (i-1+1);simpa) hy

theorem nest_mem {i j : ℤ} {x : V} {t : W ⊗[k] Z} (hx : x∈A.C i) (ht : t∈(B.join C).C j) :
    nest x t ∈ ((A.join B).join C).C (i-1+j) := by
  let U := ((A.join B).join C).C (i-1+j)
  refine B.appendH.tensor_induction C j (fun u _ => nest x u ∈ U) ?_
    (by dsimp only;rw [map_zero];exact U.zero_mem)
    (fun _ _ _ _ p q => by dsimp only;rw [map_add];exact U.add_mem p q)
    (fun _ _ _ p => by dsimp only;rw [map_smul];exact U.smul_mem _ p) t ht
  intro a b y z hab hy hz _
  dsimp only
  rw [nest_pure]
  have q := (A.join B).join_mem C (A.join_mem B hx (show y∈B.C (a+1) from hy)) hz
  rw [show i-1+(a+1)-1+b=i-1+j by omega] at q
  exact q

theorem sign_mem {i : ℤ} {x : V} (hx : x∈A.C i) : A.sign x ∈ A.C i := by
  rw [A.sign_on hx];exact (A.C i).smul_mem _ hx

#print axioms nested_d
#print axioms nest_mem
end Discrete
end HigherReconstruction.PCDual

