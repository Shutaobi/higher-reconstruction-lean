import HigherReconstruction.PDArrow
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tensor grading on discrete test complexes

Nonpositive labels make the projector sum *finite*. No unproved
local finiteness hypothesis on infinite-dimensional complexes.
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

namespace Discrete
variable (A : Discrete k V) (B : Discrete k W)

def tensorC (n : ℤ) : Submodule k (V ⊗[k] W) :=
  Submodule.span k {z | ∃ (i j : ℤ) (x : V) (y : W), i+j=n ∧ x∈A.C i ∧
    y∈B.C j ∧ z=x⊗ₜ[k]y}

theorem tensor_mem {m n : ℤ} {x : V} {y : W} (hx : x ∈ A.C m) (hy : y ∈ B.C n) :
    x⊗ₜ[k]y ∈ A.tensorC B (m+n) :=
  Submodule.subset_span ⟨m,n,x,y,rfl,hx,hy,rfl⟩

theorem tensor_induction (n : ℤ) (P : ∀ z, z ∈ A.tensorC B n → Prop)
    (pure : ∀ i j (x : V) (y : W), i+j=n → x∈A.C i → y∈B.C j →
      ∀ h, P (x⊗ₜ[k]y) h)
    (zero : P 0 ((A.tensorC B n).zero_mem))
    (add : ∀ x y hx hy, P x hx → P y hy → P (x+y) ((A.tensorC B n).add_mem hx hy))
    (smul : ∀ (r : k) x hx, P x hx → P (r • x) ((A.tensorC B n).smul_mem r hx))
    (z : V ⊗[k] W) (hz : z ∈ A.tensorC B n) : P z hz := by
  refine Submodule.span_induction (p:=P) ?_ zero add smul hz
  rintro _ ⟨i,j,x,y,h,hx,hy,rfl⟩
  exact pure i j _ _ h hx hy _

theorem tensor_nonpos {n : ℤ} {z : V ⊗[k] W} (hn : 0 < n) (hz : z ∈ A.tensorC B n) :
    z = 0 := by
  refine A.tensor_induction B n (fun z _ => z = 0) ?_ rfl
    (fun _ _ _ _ h g => by dsimp only at *;rw [h,g,add_zero])
    (fun _ _ _ h => by dsimp only at *;rw [h,smul_zero]) z hz
  intro i j x y hij hx hy _
  change x⊗ₜ[k]y = 0
  rcases le_or_gt i 0 with h|h
  · rw [B.nonpos (show 0 < j by omega) hy,TensorProduct.tmul_zero]
  · rw [A.nonpos h hx,TensorProduct.zero_tmul]

theorem tensor_cover : (⨆ n, A.tensorC B n) = ⊤ := by
  let U := ⨆ n, A.tensorC B n
  refine top_unique ?_; intro z ht
  clear ht
  change z ∈ U
  induction z using TensorProduct.induction_on with
  | zero => exact U.zero_mem
  | add x y hx hy => exact U.add_mem hx hy
  | tmul x y =>
    refine A.generate (fun u => u⊗ₜ[k]y ∈ U)
      (by dsimp only; rw [TensorProduct.zero_tmul]; exact U.zero_mem)
      (fun _ _ h g => by dsimp only at *;rw [TensorProduct.add_tmul];exact U.add_mem h g) ?_ x
    intro i v hv
    refine B.generate (fun w => v⊗ₜ[k]w ∈ U)
      (by dsimp only; rw [TensorProduct.tmul_zero]; exact U.zero_mem)
      (fun _ _ h g => by dsimp only at *;rw [TensorProduct.tmul_add];exact U.add_mem h g) ?_ y
    intro j w hw
    exact (le_iSup (A.tensorC B) (i+j)) (A.tensor_mem B hv hw)

def tensorProj (n : ℤ) : Module.End k (V ⊗[k] W) :=
  ∑ a ∈ Finset.range ((-n).toNat+1),
    TensorProduct.map (A.proj (-(a:ℤ))) (B.proj (n+(a:ℤ)))

theorem tensor_image (n : ℤ) (z : V ⊗[k] W) : A.tensorProj B n z ∈ A.tensorC B n := by
  rw [tensorProj,LinearMap.sum_apply]
  apply Submodule.sum_mem; intro a _
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact (A.tensorC B n).zero_mem
  | add x y hx hy => rw [map_add]; exact (A.tensorC B n).add_mem hx hy
  | tmul x y =>
    rw [TensorProduct.map_tmul]
    simpa [show -(a:ℤ)+(n+a)=n by omega] using
      A.tensor_mem B (A.image (-(a:ℤ)) x) (B.image (n+a) y)

theorem tensor_pure {i j : ℤ} {x : V} {y : W} (hx : x∈A.C i) (hy : y∈B.C j) (n : ℤ) :
    A.tensorProj B n (x⊗ₜ[k]y) = if i+j=n then x⊗ₜ[k]y else 0 := by
  rcases le_or_gt i 0 with hi|hi
  case inr => rw [A.nonpos hi hx,TensorProduct.zero_tmul,map_zero,ite_self]
  rcases le_or_gt j 0 with hj|hj
  case inr => rw [B.nonpos hj hy,TensorProduct.tmul_zero,map_zero,ite_self]
  rw [tensorProj,LinearMap.sum_apply]
  by_cases h : i+j=n
  · rw [if_pos h,Finset.sum_eq_single_of_mem (-i).toNat (Finset.mem_range.mpr (by omega))]
    · rw [TensorProduct.map_tmul, show -((-i).toNat:ℤ) = i by omega,
        show n+((-i).toNat:ℤ)=j by omega,A.proj_same hx,B.proj_same hy]
    · intro a _ ha
      rw [TensorProduct.map_tmul,A.proj_ne hx (show i≠-(a:ℤ) by omega),TensorProduct.zero_tmul]
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro a _
    rw [TensorProduct.map_tmul]
    by_cases he : i=-(a:ℤ)
    · rw [B.proj_ne hy (show j≠n+(a:ℤ) by omega),TensorProduct.tmul_zero]
    · rw [A.proj_ne hx he,TensorProduct.zero_tmul]

theorem tensor_piece {m : ℤ} {z : V ⊗[k] W} (hz : z ∈ A.tensorC B m) (n : ℤ) :
    A.tensorProj B n z = if m=n then z else 0 := by
  refine A.tensor_induction B m (fun z _ => A.tensorProj B n z = if m=n then z else 0)
    ?_ (by dsimp only; rw [map_zero,ite_self]) ?_ ?_ z hz
  · intro i j x y h hx hy _
    subst m; exact A.tensor_pure B hx hy n
  · intro x y _ _ h g
    dsimp only at *
    rw [map_add,h,g]; split <;> simp
  · intro c x _ h
    dsimp only at *
    rw [map_smul,h]; split <;> simp

#print axioms tensor_piece
#print axioms tensor_nonpos
#print axioms tensor_cover
end Discrete
end HigherReconstruction.PCDual

