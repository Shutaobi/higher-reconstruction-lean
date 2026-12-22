import HigherReconstruction.DiagonalPointPair

/-!
# Creation and annihilation on the two-sided point factorization

Right creation carries parity; right annihilation carries both parity
and a minus sign. This is the sign needed for the mixed CAR.
-/

namespace HigherReconstruction.DiagonalMixed
noncomputable section
open FormalDiagonalHessian CompletedDiagonalOperators DiagonalWeights
variable {A I : Type*} [CommRing A] [DecidableEq I]

abbrev e (A : Type*) [CommRing A] (i : I) : W A I := Pi.single i 1
abbrev c (A : Type*) [CommRing A] (i : I) : End A I := contract (LinearMap.proj i)

def create : I ⊕ I → Module.End (Periodic A) (End A I)
  | .inl i => left (e A i)
  | .inr i => right (e A i)

def erase : I ⊕ I → Module.End (Periodic A) (End A I)
  | .inl i => LinearMap.mulLeft _ (c A i)
  | .inr i => -((LinearMap.mulRight _ (c A i)).comp parity.toLinearMap)

omit [DecidableEq I] in
theorem e_l (i : I) (f : End A I) : erase (.inl i) f = c A i * f := rfl
omit [DecidableEq I] in
theorem e_r (i : I) (f : End A I) : erase (.inr i) f = -(parity f * c A i) := rfl

theorem create_nil (i : I ⊕ I) (f : End A I) : create i (create i f) = 0 := by
  cases i with
  | inl i => rw [create, left_apply,left_apply,← mul_assoc,wedge_sq,zero_mul]
  | inr i =>
    rw [create,right_apply,right_apply,map_mul,parity_twice,parity_wedge]
    apply LinearMap.ext
    intro x
    simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg,LinearMap.zero_apply]
    have h := DFunLike.congr_fun (wedge_sq (R := Periodic A) (e A i)) x
    simp only [Module.End.mul_apply,LinearMap.zero_apply] at h
    rw [h,map_zero,neg_zero]

theorem create_anti (i j : I ⊕ I) (f : End A I) :
    create i (create j f) = -create j (create i f) := by
  apply eq_neg_iff_add_eq_zero.mpr
  cases i <;> cases j <;> simp only [create,left_apply,right_apply,map_mul,parity_twice,parity_wedge]
  · rw [← mul_assoc,← mul_assoc,← add_mul,wedge_anticommutes,zero_mul]
  · apply LinearMap.ext
    intro x
    simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.neg_apply,
      LinearMap.zero_apply,add_neg_cancel]
  · apply LinearMap.ext
    intro x
    simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.neg_apply,
      LinearMap.zero_apply,neg_add_cancel]
  · rename_i i j
    apply LinearMap.ext
    intro x
    simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.neg_apply,
      LinearMap.zero_apply,map_neg]
    rw [← neg_add,← map_add]
    have h := DFunLike.congr_fun (wedge_anticommutes (R := Periodic A) (e A j) (e A i)) x
    simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.zero_apply] at h
    rw [h,map_zero,neg_zero]

theorem erase_create (i j : I ⊕ I) (f : End A I) :
    erase i (create j f) + create j (erase i f) = if i=j then f else 0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rw [create,left_apply,e_l,e_l,left_apply,← mul_assoc,← mul_assoc,← add_mul,c,basicCAR]
      by_cases h : i=j
      · subst i; simp [e,scalar]
      · simp [e,h,scalar]
    | inr j =>
      rw [create,right_apply,e_l,e_l,right_apply,map_mul,c,parity_contract,if_neg (by simp)]
      apply LinearMap.ext
      intro x
      simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.neg_apply,
        LinearMap.zero_apply,add_neg_cancel]
  | inr i =>
    cases j with
    | inl j =>
      rw [create,left_apply,e_r,e_r,left_apply,map_mul,parity_wedge,if_neg (by simp)]
      apply LinearMap.ext
      intro x
      simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.neg_apply,
        LinearMap.zero_apply,map_neg,neg_neg,add_neg_cancel]
    | inr j =>
      rw [create,right_apply,e_r,e_r,right_apply,map_mul,parity_twice,parity_wedge,map_neg,
        map_mul,parity_twice,c,parity_contract]
      have he : -(f * -wedge (e A j) * contract (LinearMap.proj i)) +
          -(f * -contract (LinearMap.proj i)) * wedge (e A j) =
          f * (contract (LinearMap.proj i)*wedge (e A j) + wedge (e A j)*contract (LinearMap.proj i)) := by
        apply LinearMap.ext
        intro x
        simp only [Module.End.mul_apply,LinearMap.neg_apply,LinearMap.add_apply,map_neg,map_add,neg_neg]
        exact add_comm _ _
      rw [he,basicCAR]
      by_cases h : i=j
      · subst i; simp [e,scalar]
      · simp [e,h,scalar]

variable [Fintype I]

theorem create_wt (i : I ⊕ I) (n : ℤ) (f : End A I) (hf : wt n f) :
    wt (n-1) (create i f) := by
  cases i with
  | inl i => exact left_wt _ (basis_zero A i) _ _ hf
  | inr i => exact right_wt _ (basis_zero A i) _ _ hf

omit [DecidableEq I] in
theorem c_wt (i : I) : wt 1 (c A i) := by
  have h : wt 1 (factorization (LinearMap.proj i) (0 : W A I)) :=
    factorization_pi _ _ (fun _ hx => hx i) (fun _ => Mono.zero _)
  rwa [factorization,map_zero,add_zero] at h

omit [DecidableEq I] in
theorem erase_wt (i : I ⊕ I) (n : ℤ) (f : End A I) (hf : wt n f) :
    wt (n+1) (erase i f) := by
  cases i with
  | inl i =>
    rw [e_l,add_comm n 1]
    exact (c_wt _).mul hf
  | inr i =>
    rw [e_r]
    exact ((parity_wt n f hf).mul (c_wt _)).neg

#print axioms create_nil
#print axioms create_anti
#print axioms erase_create
#print axioms erase_wt
end
end HigherReconstruction.DiagonalMixed
