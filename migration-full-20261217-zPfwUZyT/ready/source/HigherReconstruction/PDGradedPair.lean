import HigherReconstruction.PDAssoc

/-!
# Homogeneous pairings and the internal Leibniz rule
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

theorem pair_grade {i j : ℤ} {x : Dual k V} {y : Dual k W}
    (hx : x∈A.pc.C i) (hy : y∈B.pc.C j) :
    pairing x y∈(A.tensor B).pc.C (i+j) := by
  intro n hn z hz
  refine A.walk B n (fun t => pairing x y t = 0) ?_ (map_zero _)
    (fun _ _ h g => by simp only [map_add,h,g,add_zero])
    (fun _ _ h => by simp only [map_smul,h,smul_zero]) z hz
  intro a b u v hab hu hv
  rw [pairing_apply]
  by_cases h : a=i
  · rw [hy b (by omega) _ hv,mul_zero]
  · rw [hx a h _ hu,zero_mul]

namespace Arrow
variable (p : Arrow A (B.tensor C))

theorem mul_grade {i j : ℤ} {x : Dual k W} {y : Dual k Z}
    (hx : x∈B.pc.C i) (hy : y∈C.pc.C j) :
    p.mulTest x y∈A.pc.C (i+j) := p.pc.graded (pair_grade hx hy)

theorem mul_diff (x : Dual k W) (y : Dual k Z) :
    A.pc.d (p.mulTest x y) =
      p.mulTest (B.pc.d x) y + p.mulTest (transpose B.sign x) (C.pc.d y) := by
  rw [mulTest,←p.pc.comm,completed_d_apply,map_add];rfl

theorem mul_add_left (x x' : Dual k W) (y : Dual k Z) :
    p.mulTest (x+x') y = p.mulTest x y + p.mulTest x' y := by
  have h : pairing (x+x') y = pairing x y + pairing x' y := by
    apply TensorProduct.ext'; intro u v
    simp only [pairing_apply,LinearMap.add_apply,add_mul]
  rw [mulTest,h,map_add];rfl

theorem mul_add_right (x : Dual k W) (y y' : Dual k Z) :
    p.mulTest x (y+y') = p.mulTest x y + p.mulTest x y' := by
  have h : pairing x (y+y') = pairing x y + pairing x y' := by
    apply TensorProduct.ext';intro u v
    simp only [pairing_apply,LinearMap.add_apply,mul_add]
  rw [mulTest,h,map_add];rfl

theorem mul_smul_left (r : k) (x : Dual k W) (y : Dual k Z) :
    p.mulTest (r•x) y = r • p.mulTest x y := by
  have h : pairing (r•x) y = r • pairing x y := by
    apply TensorProduct.ext';intro u v
    simp only [pairing_apply,LinearMap.smul_apply,smul_eq_mul,mul_assoc]
  rw [mulTest,h,map_smul];rfl

theorem mul_smul_right (r : k) (x : Dual k W) (y : Dual k Z) :
    p.mulTest x (r•y) = r • p.mulTest x y := by
  have h : pairing x (r•y) = r • pairing x y := by
    apply TensorProduct.ext';intro u v
    simp only [pairing_apply,LinearMap.smul_apply,smul_eq_mul,mul_left_comm]
  rw [mulTest,h,map_smul];rfl

def bilinear : Dual k W →ₗ[k] Dual k Z →ₗ[k] Dual k V :=
  LinearMap.mk₂ k p.mulTest p.mul_add_left p.mul_smul_left p.mul_add_right p.mul_smul_right

#print axioms mul_diff
#print axioms mul_grade
#print axioms bilinear
end Arrow
end HigherReconstruction.PCDual

