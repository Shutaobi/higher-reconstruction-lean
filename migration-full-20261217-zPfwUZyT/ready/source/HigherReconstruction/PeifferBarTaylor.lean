import HigherReconstruction.PeifferBarBasis

/-! # Evaluation on arbitrary (including non-basis) suspended inputs -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

variable {A M Λ D C : Type u}
  [Ring A] [Ring Λ] [Algebra k A] [Algebra k Λ]
  [AddCommGroup M] [Module k M] [AddCommGroup D] [Module k D]
  [CommRing C] [Module C M] [SMulCommClass C k M]

open PeifferLinear PeifferBridge

structure Coeff (k V W : Type u) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] where
  a : V →ₗ[k] W
  b : V →ₗ[k] V →ₗ[k] W
  c : V →ₗ[k] V →ₗ[k] V →ₗ[k] W

namespace Coeff
variable (P : Chart k A M) (Q : Chart k Λ D)
  (O : Coeff k (A × M) (Λ × D))

def raw : List P.Idx → Letters k Q.Idx
  | [i] => Q.ev.symm (O.a (P.elt i))
  | [i,j] => Q.ev.symm (O.b (P.elt i) (P.elt j))
  | [i,j,l] => Q.ev.symm (O.c (P.elt i) (P.elt j) (P.elt l))
  | _ => 0

def read : Words k P.Idx →ₗ[k] Λ × D := Q.ev.toLinearMap.comp (taylor (raw P Q O))

theorem single_ev (i : P.Idx) (r : k) : P.ev (Finsupp.single i r) = r • P.elt i := by
  rw [Chart.elt,← map_smul, Finsupp.smul_single',mul_one]

theorem read₁ (x : Letters k P.Idx) : read P Q O (letter x) = O.a (P.ev x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' h h' => rw [map_add,map_add,h,h',map_add,map_add]
  | single i r =>
    rw [letter_single,map_smul,single_ev,map_smul]
    simp only [read, LinearMap.comp_apply,LinearEquiv.coe_coe,taylor_word,raw,
      LinearEquiv.apply_symm_apply]

theorem read₂ (x y : Letters k P.Idx) :
    read P Q O (letter x * letter y) = O.b (P.ev x) (P.ev y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' h h' => rw [map_add,add_mul,map_add,h,h',map_add,map_add,LinearMap.add_apply]
  | single i r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' h h' => rw [map_add,mul_add,map_add,h,h',map_add,map_add]
    | single j s =>
      rw [letter_single,letter_single,smul_mul_assoc,mul_smul_comm,← word_append]
      simp only [List.cons_append,List.nil_append,map_smul,single_ev,LinearMap.smul_apply]
      simp only [read,LinearMap.comp_apply,LinearEquiv.coe_coe,taylor_word,raw,
        LinearEquiv.apply_symm_apply,smul_smul,mul_comm]

theorem read₃ (x y z : Letters k P.Idx) :
    read P Q O (letter x * letter y * letter z) = O.c (P.ev x) (P.ev y) (P.ev z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' h h' => rw [map_add,add_mul,add_mul,map_add,h,h',map_add,map_add,
      LinearMap.add_apply,LinearMap.add_apply]
  | single i r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' h h' => rw [map_add,mul_add,add_mul,map_add,h,h',map_add,map_add,LinearMap.add_apply]
    | single j s =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z z' h h' => rw [map_add,mul_add,map_add,h,h',map_add,map_add]
      | single l t =>
        rw [letter_single,letter_single,smul_mul_assoc,mul_smul_comm,← word_append,letter_single,
          smul_mul_assoc,smul_mul_assoc,mul_smul_comm,← word_append]
        simp only [List.cons_append,List.nil_append,map_smul,single_ev,LinearMap.smul_apply]
        simp only [read,LinearMap.comp_apply,LinearEquiv.coe_coe,taylor_word,raw,
          LinearEquiv.apply_symm_apply,smul_smul,mul_comm,mul_left_comm]

theorem read₄ (s t : List P.Idx) (x : Letters k P.Idx) (len : s.length+t.length = 3) :
    read P Q O (word s * letter x * word t) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' h h' => rw [map_add,mul_add,add_mul,map_add,h,h',zero_add]
  | single i r =>
    rw [letter_single,mul_smul_comm,smul_mul_assoc,← word_append,← word_append,map_smul]
    have hl : (s++[i]++t).length = 4 := by simp;omega
    generalize s++[i]++t = z at hl ⊢
    have h : z ≠ [] := by intro e;rw [e] at hl;contradiction
    match z with
    | [a] | [a,b] | [a,b,c] => simp at hl
    | a::b::c::e::tl => simp only [read,LinearMap.comp_apply,taylor_word,raw,map_zero,smul_zero]

end Coeff

#print axioms Coeff.read₃
#print axioms Coeff.read₄
end HigherReconstruction.PeifferBar

