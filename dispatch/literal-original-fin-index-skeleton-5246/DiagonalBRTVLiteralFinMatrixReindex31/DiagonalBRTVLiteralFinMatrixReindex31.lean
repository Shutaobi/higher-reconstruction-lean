import HigherReconstruction.DiagonalBRTVObjects

/-! Reindex the original finite matrices without modifying the entries,
trace or grading. The coordinate equivalence is a proof-carrying
factorization reorder, not an identification through cohomology. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u
variable {A : Type u} {J L : Type}

def literalFinMatrixReindex31 (e : J ≃ L) (D : Matrix J J A) : Matrix L L A :=
  Matrix.of (fun i j => D (e.symm i) (e.symm j))

variable [CommRing A] [Fintype J] [Fintype L]

theorem literalFinMatrixReindex_mul31 (e : J ≃ L) (D W : Matrix J J A) :
    literalFinMatrixReindex31 e (D * W) =
      literalFinMatrixReindex31 e D * literalFinMatrixReindex31 e W := by
  ext i j
  simp only [literalFinMatrixReindex31,Matrix.mul_apply,Matrix.of_apply]
  exact (Equiv.sum_comp e.symm (fun a : J => D (e.symm i) a * W a (e.symm j))).symm

omit [Fintype J] [Fintype L] in
theorem literalFinMatrixReindex_smul31 (e : J ≃ L) (a : A) (D : Matrix J J A) :
    literalFinMatrixReindex31 e (a • D) = a • literalFinMatrixReindex31 e D := by
  ext i j
  rfl

omit [Fintype J] [Fintype L] in
theorem literalFinMatrixReindex_one31 [DecidableEq J] [DecidableEq L] (e : J ≃ L) :
    literalFinMatrixReindex31 e (1 : Matrix J J A) = 1 := by
  ext i j
  change (1 : Matrix J J A) (e.symm i) (e.symm j) = (1 : Matrix L L A) i j
  by_cases hij : i=j
  · subst j
    simp
  · have he : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
    rw [Matrix.one_apply,Matrix.one_apply,if_neg he,if_neg hij]

#print axioms literalFinMatrixReindex_mul31
#print axioms literalFinMatrixReindex_smul31
#print axioms literalFinMatrixReindex_one31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
