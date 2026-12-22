import HigherReconstruction.HHBarFree
import HigherReconstruction.BarDesuspension

/-!
# Checking the Leibniz sign for the dg realization of the Q-side bar

We derive the Leibniz rule on homogeneous basis elements from the actual
arity-two Stasheff identity. In particular, the sign used on the final Q
differential in basisBoundary is not an independently chosen convention.
-/

namespace HigherReconstruction.HHBarMap

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.BarDesuspension

variable {k A R Q : Type*} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  (M : Model k A R)

theorem b_two (a b : A) :
    M.b (word [a,b]) =
      letter (M.m [a]) * word [b] + (letter (M.m [a,b]) +
      koszulSign k (M.g a) • (word [a] * letter (M.m [b]))) := by
  have sites : insertionSites [a,b] = [([], [a],[b]), ([],[a,b],[]),([a],[b],[])] := rfl
  rw [Model.b,insertionBar_word,sites]
  simp [insertAt, degree, koszulSign, word_nil]

theorem taylor_letter (x : Letters k A) : taylor M.m (letter x) = M.d₁ x := by
  have e : (taylor M.m).comp letter = M.d₁ := by
    apply ext_letter
    intro a
    simp [taylor_word,Model.d₁]
  exact LinearMap.congr_fun e x

theorem stasheff_two (a b : A) :
    taylor M.m (letter (M.m [a]) * word [b]) +
      (M.d₁ (M.m [a,b]) + koszulSign k (M.g a) •
      taylor M.m (word [a] * letter (M.m [b]))) = 0 := by
  have e : (taylor M.m).comp M.b = 0 := by
    rw [← corestrict_insertion]
    change (corestrict.comp M.b).comp M.b = 0
    rw [LinearMap.comp_assoc,show M.b.comp M.b = 0 from M.square, LinearMap.comp_zero]
  have h := LinearMap.congr_fun e (word [a,b])
  rwa [LinearMap.comp_apply, b_two, map_add, map_add, map_smul,taylor_letter,LinearMap.zero_apply] at h

namespace DGSide
variable {M} (P : DGSide M Q)

noncomputable def product : Letters k A →ₗ[k] Letters k A →ₗ[k] Letters k A :=
  ((LinearMap.mul k Q).compl₁₂ P.unsuspend.toLinearMap
    P.unsuspend.toLinearMap).compr₂ P.unsuspend.symm.toLinearMap

@[simp] theorem product_apply (x y : Letters k A) :
    P.unsuspend (P.product x y) = P.unsuspend x * P.unsuspend y :=
  P.unsuspend.apply_symm_apply _

theorem binary_vec (x y : Letters k A) (j : ℤ) (wt : ∀ i ∈ x.support, M.g i = j) :
    P.unsuspend (taylor M.m (letter x * letter y)) =
      koszulSign k j • (P.unsuspend x * P.unsuspend y) := by
  have basis : ∀ a b, taylor M.m (word [a,b]) =
      koszulSign k (M.g a) • P.product (Finsupp.single a 1) (Finsupp.single b 1) := by
    intro a b
    apply P.unsuspend.injective
    rw [taylor_word,map_smul,product_apply]
    exact P.binary a b
  rw [signed_binary _ M.g P.product basis,product_apply,parityLetter_grade M.g j x wt,
    map_smul,smul_mul_assoc]

theorem dQ_product (a b : A) :
    P.dQ (P.unsuspend (Finsupp.single a 1) * P.unsuspend (Finsupp.single b 1)) =
      P.dQ (P.unsuspend (Finsupp.single a 1)) * P.unsuspend (Finsupp.single b 1) +
      koszulSign k (M.g a + 1) • (P.unsuspend (Finsupp.single a 1) *
                                  P.dQ (P.unsuspend (Finsupp.single b 1))) := by
  have ha : ∀ i ∈ (M.m [a]).support, M.g i = M.g a + 1 := fun i hi => by
    simpa [degree] using M.grade [a] (by simp) i hi
  have hb : ∀ i ∈ (Finsupp.single a (1:k)).support, M.g i = M.g a := fun i hi => by
    obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single i a (1:k)).mp hi
    rfl
  have l : P.unsuspend (taylor M.m (letter (M.m [a]) * word [b])) =
      koszulSign k (M.g a + 1) • (P.unsuspend (M.m [a]) * P.unsuspend (Finsupp.single b 1)) := by
    simpa only [letter_single,one_smul] using P.binary_vec _ (Finsupp.single b 1) _ ha
  have r : P.unsuspend (taylor M.m (word [a] * letter (M.m [b]))) =
      koszulSign k (M.g a) • (P.unsuspend (Finsupp.single a 1) * P.unsuspend (M.m [b])) := by
    simpa only [letter_single,one_smul] using P.binary_vec _ (M.m [b]) _ hb
  have e : P.unsuspend (M.d₁ (M.m [a,b])) = - P.dQ (P.unsuspend (M.m [a,b])) := by
    rw [P.dQ_apply,neg_neg]
  have h := congrArg P.unsuspend (stasheff_two M a b)
  rw [map_add,map_add,map_smul,map_zero,l,r,sign_smul_involutive, ← neg_sign,
      neg_smul, e,
      P.binary, map_smul] at h
  have hh := congrArg (fun z : Q => koszulSign k (M.g a) • z) h
  simp only [smul_add,smul_neg,sign_smul_involutive,smul_zero] at hh
  rw [P.dQ_apply,P.dQ_apply, Model.d₁,unary_single,unary_single,← neg_sign,
    neg_smul,mul_neg,smul_neg,neg_neg,neg_mul]
  exact by
    generalize P.unsuspend (M.m [a]) * P.unsuspend (Finsupp.single b 1) = x at *
    generalize P.dQ (P.unsuspend (Finsupp.single a 1) * P.unsuspend (Finsupp.single b 1)) = y at *
    generalize koszulSign k (M.g a) • (P.unsuspend (Finsupp.single a 1) * P.unsuspend (M.m [b])) = z at *
    calc
      y = y + (-x + (-y+z)) := by rw [hh, add_zero]
      _ = -x + z := by abel

end DGSide
end HigherReconstruction.HHBarMap

