import HigherReconstruction.PDPairTests

/-!
# The two genuine multiplication projectors from a closed degree-zero element

Slanting a tensor of tests by a homogeneous cocycle of degree zero
is a chain map. This supplies continuous left and right multiplication
on the completed side, before assuming idempotence.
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

structure Closed (A : Discrete k V) where
  e : Dual k V
  grade : e∈A.pc.C 0
  cycle : A.pc.d e = 0

namespace Closed

variable (p : Closed A) (q : Closed B)

theorem d_eq (x : V) : p.e (A.d x) = 0 := LinearMap.congr_fun p.cycle x

theorem sign_eq (x : V) : p.e (A.sign x) = p.e x := by
  have h := LinearMap.congr_fun (pc_sign p.grade) x
  simpa [transpose_apply,Discrete.parity] using h

def leftMap (_B : Discrete k W) : V ⊗[k] W →ₗ[k] W :=
  (TensorProduct.lid k W).toLinearMap.comp (TensorProduct.map p.e LinearMap.id)

def rightMap (_A : Discrete k V) : V ⊗[k] W →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap.comp (TensorProduct.map LinearMap.id q.e)

theorem left_pure (x : V) (y : W) : p.leftMap B (x⊗ₜ[k]y) = p.e x • y := by
  rw [leftMap,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,
    LinearEquiv.coe_coe,TensorProduct.lid_tmul]

theorem right_pure (x : V) (y : W) : q.rightMap A (x⊗ₜ[k]y) = q.e y • x := by
  rw [rightMap,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,
    LinearEquiv.coe_coe,TensorProduct.rid_tmul]

def left (B : Discrete k W) : Arrow (A.tensor B) B where
  f := p.leftMap B
  graded := by
    intro n z hz
    refine A.tensor_induction B n (fun t _ => p.leftMap B t ∈ B.C n) ?_
      (by dsimp only;rw [map_zero];exact (B.C n).zero_mem)
      (fun _ _ _ _ u v => by dsimp only;rw [map_add];exact (B.C n).add_mem u v)
      (fun _ _ _ u => by dsimp only;rw [map_smul];exact (B.C n).smul_mem _ u) z hz
    intro i j x y hij hx hy _
    dsimp only
    rw [left_pure]
    by_cases hi : i=0
    · rw [show n=j by omega];exact (B.C j).smul_mem _ hy
    · rw [p.grade i hi x hx,zero_smul];exact (B.C _).zero_mem
  comm := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      rw [Discrete.tensor_d,map_add,left_pure,left_pure,left_pure,p.d_eq,p.sign_eq,
        zero_smul,zero_add,map_smul]

def right (A : Discrete k V) : Arrow (A.tensor B) A where
  f := q.rightMap A
  graded := by
    intro n z hz
    refine A.tensor_induction B n (fun t _ => q.rightMap A t ∈ A.C n) ?_
      (by dsimp only;rw [map_zero];exact (A.C n).zero_mem)
      (fun _ _ _ _ u v => by dsimp only;rw [map_add];exact (A.C n).add_mem u v)
      (fun _ _ _ u => by dsimp only;rw [map_smul];exact (A.C n).smul_mem _ u) z hz
    intro i j x y hij hx hy _
    dsimp only
    rw [right_pure]
    by_cases hj : j=0
    · rw [show n=i by omega];exact (A.C i).smul_mem _ hx
    · rw [q.grade j hj y hy,zero_smul];exact (A.C _).zero_mem
  comm := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      rw [Discrete.tensor_d,map_add,right_pure,right_pure,right_pure,q.d_eq,
        zero_smul,add_zero,map_smul]

theorem left_pc (B : Discrete k W) (m : Dual k W) :
    (p.left B).pc.f m = pairing p.e m := by
  apply TensorProduct.ext';intro x y
  change m (p.leftMap B (x⊗ₜ[k]y)) = _
  rw [left_pure,map_smul,pairing_apply,smul_eq_mul]

theorem right_pc (A : Discrete k V) (l : Dual k V) :
    (q.right A).pc.f l = pairing l q.e := by
  apply TensorProduct.ext';intro x y
  change l (q.rightMap A (x⊗ₜ[k]y)) = _
  rw [right_pure,map_smul,pairing_apply,smul_eq_mul,mul_comm]

#print axioms left_pc
#print axioms right_pc
end Closed
end HigherReconstruction.PCDual

