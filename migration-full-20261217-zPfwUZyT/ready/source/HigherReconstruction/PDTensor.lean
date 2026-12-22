import HigherReconstruction.PDGradedTensor
import HigherReconstruction.PDHomotopy

/-!
# The actual Koszul differential on the tensor of discrete test complexes

Transpose is the completed tensor differential on the dual complexes.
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

def tensorD : Module.End k (V ⊗[k] W) :=
  TensorProduct.map A.d LinearMap.id + TensorProduct.map A.sign B.d

theorem tensorD_pure (x : V) (y : W) :
    A.tensorD B (x⊗ₜ[k]y) = A.d x ⊗ₜ[k] y + A.sign x ⊗ₜ[k] B.d y := by
  simp only [tensorD,LinearMap.add_apply,TensorProduct.map_tmul,LinearMap.id_apply]

theorem tensor_sq (z : V ⊗[k] W) : A.tensorD B (A.tensorD B z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | tmul x y =>
    rw [tensorD_pure,map_add,tensorD_pure,tensorD_pure,A.sq,B.sq,A.sign_d,
      TensorProduct.zero_tmul,TensorProduct.tmul_zero,TensorProduct.neg_tmul,
      zero_add,add_zero,neg_add_cancel]

theorem tensor_shift {n : ℤ} {z : V ⊗[k] W} (hz : z∈A.tensorC B n) :
    A.tensorD B z ∈ A.tensorC B (n-1) := by
  let U := A.tensorC B (n-1)
  refine A.tensor_induction B n (fun t _ => A.tensorD B t ∈ U) ?_
    (by dsimp only; rw [map_zero]; exact U.zero_mem)
    (fun _ _ _ _ h g => by dsimp only at *;rw [map_add]; exact U.add_mem h g)
    (fun _ _ _ h => by dsimp only at *;rw [map_smul];exact U.smul_mem _ h) z hz
  intro i j x y h hx hy _
  dsimp only
  rw [tensorD_pure]
  apply U.add_mem
  · have q := A.tensor_mem B (A.shift hx) hy
    rw [show i-1+j=n-1 by omega] at q
    exact q
  · have q := A.tensor_mem B (show A.sign x ∈ A.C i by rw [A.sign_on hx]; exact (A.C i).smul_mem _ hx) (B.shift hy)
    rw [show i+(j-1)=n-1 by omega] at q
    exact q

def tensor : Discrete k (V ⊗[k] W) where
  C := A.tensorC B
  proj := A.tensorProj B
  image := A.tensor_image B
  onPiece := A.tensor_piece B
  cover := A.tensor_cover B
  nonpos := A.tensor_nonpos B
  d := A.tensorD B
  sq := A.tensor_sq B
  shift := A.tensor_shift B

theorem tensor_d (x : V) (y : W) :
    (A.tensor B).d (x⊗ₜ[k]y) = A.d x ⊗ₜ[k] y + A.sign x ⊗ₜ[k] B.d y :=
  A.tensorD_pure B x y

theorem tensor_sign (x : V) (y : W) :
    (A.tensor B).sign (x⊗ₜ[k]y) = A.sign x ⊗ₜ[k] B.sign y := by
  refine A.generate (fun z => (A.tensor B).sign (z⊗ₜ[k]y) = A.sign z ⊗ₜ[k] B.sign y)
    (by simp) (fun _ _ h g => by simp only [TensorProduct.add_tmul,map_add,h,g]) ?_ x
  intro i u hu
  refine B.generate (fun z => (A.tensor B).sign (u⊗ₜ[k]z) = A.sign u ⊗ₜ[k] B.sign z)
    (by simp) (fun _ _ h g => by simp only [TensorProduct.tmul_add,map_add,h,g]) ?_ y
  intro j w hw
  rcases le_or_gt i 0 with hi|hi
  case inr => rw [A.nonpos hi hu];simp
  rcases le_or_gt j 0 with hj|hj
  case inr => rw [B.nonpos hj hw];simp
  rw [(A.tensor B).sign_on (n:=i+j) (A.tensor_mem B hu hw),A.sign_on hu,B.sign_on hw,
    parity_add k hi hj,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul]

end Discrete

variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

variable {X : Type u} [AddCommGroup X] [Module k X] {D : Discrete k X}

namespace Arrow

def tensor (F : Arrow A B) (G : Arrow C D) : Arrow (A.tensor C) (B.tensor D) where
  f := TensorProduct.map F.f G.f
  graded := by
    intro n z hz
    let U := (B.tensor D).C n
    refine A.tensor_induction C n (fun t _ => TensorProduct.map F.f G.f t ∈ U)
      ?_ (by dsimp only; rw [map_zero]; exact U.zero_mem)
      (fun _ _ _ _ h g => by dsimp only at *;rw [map_add];exact U.add_mem h g)
      (fun _ _ _ h => by dsimp only at *;rw [map_smul];exact U.smul_mem _ h) z hz
    intro i j x y h hx hy _
    dsimp only
    subst n
    rw [TensorProduct.map_tmul]
    exact B.tensor_mem D (F.graded hx) (G.graded hy)
  comm := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,map_add]
    | tmul x y =>
      simp only [TensorProduct.map_tmul,Discrete.tensor_d,map_add,F.sign_comm,F.comm,G.comm]

theorem tensor_apply (F : Arrow A B) (G : Arrow C D) (x : V) (y : Z) :
    (F.tensor G).f (x⊗ₜ[k]y) = F.f x⊗ₜ[k]G.f y := TensorProduct.map_tmul _ _ _ _
#print axioms tensor_apply
#print axioms Discrete.tensor_sign
end Arrow
end HigherReconstruction.PCDual

