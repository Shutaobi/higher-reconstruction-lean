import HigherReconstruction.HHSharpBinary

/-! # Associativity gives the suspended bar equation in all arities. -/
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
open HigherReconstruction.BarNormalizedDefect
namespace Grading
variable (D : Grading k Q R)

theorem m_other {l : List D.Idx} (h : l.length ≠ 2) : D.m l = 0 := by
  match l with
  | [] | [_] | _::_::_::_ => rfl
  | [_,_] => exact (h rfl).elim

theorem miss (l r : List D.Idx) (v : Letters k D.Idx) (h : l.length + r.length ≠ 1) :
    taylor D.m (word l * letter v * word r) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih jh => rw [map_add,mul_add,add_mul,map_add,ih,jh,zero_add]
  | single i c =>
    have s : taylor D.m (word (l ++ [i] ++ r)) = D.m (l ++ [i] ++ r) := by
      cases l <;> rw [taylor_word] <;> rfl
    rw [letter_single,mul_smul_comm,smul_mul_assoc,← word_append,← word_append,map_smul,
      s,D.m_other,smul_zero]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem square_off {l : List D.Idx} (h : l.length ≠ 3) :
    taylor D.m (insertionBar D.g D.m (word l)) = 0 := by
  rw [insertion_term]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨⟨u,v,w'⟩,hw,rfl⟩ := List.mem_map.mp hy
  obtain ⟨e,_⟩ := mem_insertionSites.mp hw
  by_cases hv : v.length = 2
  · have ne : u.length + w'.length ≠ 1 := by
      rw [← e,List.length_append,List.length_append] at h
      omega
    rw [D.miss u w' _ ne, smul_zero]
  · rw [D.m_other hv]
    simp

theorem m_one (a : D.Idx) : D.m [a] = 0 := rfl
theorem m_three (a b c : D.Idx) : D.m [a,b,c] = 0 := rfl

theorem square_three (a b c : D.Idx) :
    taylor D.m (insertionBar D.g D.m (word [a,b,c])) = 0 := by
  have e : insertionBar D.g D.m (word [a,b,c]) =
      letter (D.m [a,b]) * word [c] +
      koszulSign k (D.g a) • (word [a] * letter (D.m [b,c])) := by
    simp [insertionBar_word,insertionSites,splits,insertAt,m_one,m_three,
      degree,word_nil,sign_zero]
  apply D.basis.repr.symm.injective
  rw [e,map_add,map_smul,map_add,map_smul,map_zero,
    D.first _ c _ (D.pair_grade a b),D.second,D.binary,D.binary,
    ← neg_sign,koszulSign_add,neg_smul,smul_mul_assoc,mul_smul_comm,mul_assoc,
    mul_smul,smul_comm (koszulSign k (D.g b)) (koszulSign k (D.g a)),neg_add_cancel]

theorem square : (insertionBar D.g D.m).comp (insertionBar D.g D.m) = 0 := by
  apply (odd_square D.m_grade).detect rfl rfl
  apply ext_word
  intro l
  change corestrict (insertionBar D.g D.m (insertionBar D.g D.m (word l))) = 0
  rw [← LinearMap.comp_apply,corestrict_insertion]
  match l with
  | [a,b,c] => exact D.square_three a b c
  | [] | [_] | [_,_] | _::_::_::_::_ => exact D.square_off (by simp)

end Grading

end HigherReconstruction.HHSharp
