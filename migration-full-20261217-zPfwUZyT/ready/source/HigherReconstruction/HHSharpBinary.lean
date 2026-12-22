import HigherReconstruction.HHSharpBasis
import HigherReconstruction.PeifferBarBound

/-!
# Binary suspended operation on the chosen homogeneous basis
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

open HigherReconstruction.PeifferBar

namespace Grading
variable (D : Grading k Q R)

def g (i : D.Idx) : ℤ := D.wt i - 1

def m : List D.Idx → Letters k D.Idx
  | [i,j] => koszulSign k (D.g i) • D.basis.repr (D.basis i * D.basis j)
  | _ => 0

theorem binary (i j : D.Idx) :
    D.basis.repr.symm (D.m [i,j]) = koszulSign k (D.g i) • (D.basis i * D.basis j) := by
  rw [m,map_smul,LinearEquiv.symm_apply_apply]

theorem m_grade : Weight D.g D.m := by
  intro w _
  match w with
  | [i,j] =>
    intro a ha
    have h : D.m [i,j] = D.basis.repr (koszulSign k (D.g i) • (D.basis i * D.basis j)) := by
      rw [m,map_smul]
    rw [h] at ha
    have v := D.support_of_mem (Submodule.smul_mem _
      (koszulSign k (D.g i)) (D.product (D.basis_mem i) (D.basis_mem j))) ha
    simp only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,g]
    omega
  | [] | [_] | _::_::_::_ => simp [m]

theorem pair_grade (i j : D.Idx) : ∀ a ∈ (D.m [i,j]).support,
    D.g a = D.g i + D.g j + 1 := by
  simpa only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
    D.m_grade [i,j] (by simp)

theorem basis_single (i : D.Idx) :
    D.basis.repr.symm (Finsupp.single i 1) = D.basis i := by
  rw [← D.basis.repr_self i,LinearEquiv.symm_apply_apply]

theorem first (x : Letters k D.Idx) (b : D.Idx) (s : ℤ)
    (hx : ∀ a ∈ x.support, D.g a = s) :
    D.basis.repr.symm (taylor D.m (letter x * word [b])) =
      koszulSign k s • (D.basis.repr.symm x * D.basis b) := by
  have e : x = ∑ a ∈ x.support, x a • Finsupp.single a 1 := by
    simp only [Finsupp.smul_single',mul_one]
    exact (Finsupp.sum_single x).symm
  conv_lhs => rw [e]
  conv_rhs => rw [e]
  rw [map_sum,Finset.sum_mul,map_sum,map_sum,map_sum,Finset.sum_mul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [map_smul,letter_single,one_smul,smul_mul_assoc,← word_append,
    taylor_word,D.basis_single,List.cons_append,List.nil_append]
  rw [D.binary,hx a ha,smul_comm]

theorem second (a : D.Idx) (x : Letters k D.Idx) :
    D.basis.repr.symm (taylor D.m (word [a] * letter x)) =
      koszulSign k (D.g a) • (D.basis a * D.basis.repr.symm x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ r s => simp only [map_add,mul_add,smul_add,r,s]
  | single b r =>
    have e : Finsupp.single b r = r • Finsupp.single b (1:k) := by
      rw [Finsupp.smul_single',mul_one]
    rw [e,map_smul,letter_single,one_smul,mul_smul_comm,← word_append,
      map_smul,taylor_word,map_smul,map_smul,D.basis_single,mul_smul_comm]
    change r • D.basis.repr.symm (D.m [a,b]) = _
    rw [D.binary,smul_comm]

end Grading

end HigherReconstruction.HHSharp
