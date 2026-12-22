import HigherReconstruction.DiagonalBRTVLiteralFinMatrixReindex31

/-! Literal permutation matrices implementing the finite basis
reindex; exact inverse and contractions in the coefficient ring.
These identities do not pass to cohomology or change the model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u
variable {A : Type u} [CommRing A] {J L M : Type}

def literalFinPermutation31 [DecidableEq L] (e : J ≃ L) : Matrix L J A :=
  Matrix.of (fun i j => if e j=i then 1 else 0)

theorem literalFinPermutation_mul_right31 [Fintype L] [DecidableEq L] (e : J ≃ L)
    (W : Matrix M L A) (i : M) (j : J) :
    (W * literalFinPermutation31 (A:=A) e : Matrix M J A) i j = W i (e j) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (e j)]
  · simp [literalFinPermutation31]
  · intro l _ h
    have h' : e j ≠ l := Ne.symm h
    simp [literalFinPermutation31,h']
  · simp

theorem literalFinPermutation_mul_left31 [Fintype J] [DecidableEq L] (e : J ≃ L)
    (W : Matrix J M A) (i : L) (j : M) :
    (literalFinPermutation31 (A:=A) e * W : Matrix L M A) i j = W (e.symm i) j := by
  classical
  rw [Matrix.mul_apply,Finset.sum_eq_single (e.symm i)]
  · simp [literalFinPermutation31]
  · intro l _ h
    have h' : e l ≠ i := fun he => h (e.injective (he.trans (e.apply_symm_apply i).symm))
    simp [literalFinPermutation31,h']
  · simp

theorem literalFinPermutation_inverse_left31 [Fintype L] [DecidableEq J] [DecidableEq L]
    (e : J ≃ L) :
    literalFinPermutation31 e.symm * literalFinPermutation31 e = (1 : Matrix J J A) := by
  ext i j
  rw [literalFinPermutation_mul_left31]
  change (if e j=e i then (1:A) else 0) = (1 : Matrix J J A) i j
  rw [Matrix.one_apply]
  by_cases h : i=j
  · subst j
    simp
  · have h' : e j ≠ e i := fun h' => h ((e.injective h').symm)
    rw [if_neg h',if_neg h]

theorem literalFinPermutation_inverse_right31 [Fintype J] [DecidableEq J] [DecidableEq L]
    (e : J ≃ L) :
    literalFinPermutation31 e * literalFinPermutation31 e.symm = (1 : Matrix L L A) :=
  literalFinPermutation_inverse_left31 e.symm

theorem literalFinPermutation_intertwines31 [Fintype J] [Fintype L] [DecidableEq L]
    (e : J ≃ L) (D : Matrix J J A) :
    literalFinMatrixReindex31 e D * literalFinPermutation31 e =
      literalFinPermutation31 e * D := by
  ext i j
  rw [literalFinPermutation_mul_right31,literalFinPermutation_mul_left31]
  change D (e.symm i) (e.symm (e j)) = D (e.symm i) j
  rw [Equiv.symm_apply_apply]

theorem literalFinPermutation_intertwines_inverse31 [Fintype J] [Fintype L] [DecidableEq J]
    (e : J ≃ L) (D : Matrix J J A) :
    D * literalFinPermutation31 e.symm =
      literalFinPermutation31 e.symm * literalFinMatrixReindex31 e D := by
  ext i j
  rw [literalFinPermutation_mul_right31,literalFinPermutation_mul_left31]
  change D i (e.symm j) = D (e.symm (e i)) (e.symm j)
  rw [Equiv.symm_apply_apply]

#print axioms literalFinPermutation_mul_right31
#print axioms literalFinPermutation_mul_left31
#print axioms literalFinPermutation_inverse_left31
#print axioms literalFinPermutation_inverse_right31
#print axioms literalFinPermutation_intertwines31
#print axioms literalFinPermutation_intertwines_inverse31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
