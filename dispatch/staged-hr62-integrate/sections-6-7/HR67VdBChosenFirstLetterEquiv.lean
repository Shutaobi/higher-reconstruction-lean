import HigherReconstruction.HR67VdBChosenLengthOneFrame

/-! Inverse of the actual chosen first-layer array. In the degree-zero
corners use the same finite basis coordinate map; in the opposite
corners use the same perfect pairing and construct the functional on
that very basis. Time is unchanged. No completed comparison is given. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open scoped Classical

universe u
variable {k I : Type u} [Field k] {B W V : I → I → Type u}
  [∀ i j, AddCommGroup (W i j)] [∀ i j, Module k (W i j)]
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module k (V i j)]
  [∀ i j, Finite (B i j)]
  (b : ∀ i j, Module.Basis (B i j) k (W i j))
  (eta : ∀ i j, V i j ≃ₗ[k] (W i j →ₗ[k] k))

def vdBChosenFirstLetterArrayInverse (z : Letter I (VdBChosenArrowIndex B) → k) :
    VdBChosenGeneratorBlocks k W V :=
  ((fun i j => (b i j).equivFun.symm (fun a => z (PCDual.GZ.original ⟨i,j,a⟩))),
   ((fun i j => (eta i j).symm ((b i j).constr k (fun a => z (PCDual.GZ.reverse ⟨i,j,a⟩)))),
    fun i => z (PCDual.GZ.time i)))

theorem vdBChosenFirstLetterArray_inverse_left (x : VdBChosenGeneratorBlocks k W V) :
    vdBChosenFirstLetterArrayInverse b eta (vdBChosenFirstLetterArray b eta x) = x := by
  apply Prod.ext
  · funext i j
    change (b i j).equivFun.symm (fun a => (b i j).repr (x.1 i j) a) = x.1 i j
    exact (b i j).equivFun.symm_apply_apply (x.1 i j)
  · apply Prod.ext
    · funext i j
      change (eta i j).symm ((b i j).constr k (fun a => eta i j (x.2.1 i j) (b i j a))) =
        x.2.1 i j
      rw [Module.Basis.constr_self, LinearEquiv.symm_apply_apply]
    · rfl

theorem vdBChosenFirstLetterArray_inverse_right (z : Letter I (VdBChosenArrowIndex B) → k) :
    vdBChosenFirstLetterArray b eta (vdBChosenFirstLetterArrayInverse b eta z) = z := by
  funext l
  rcases l with ((a | a) | i)
  · let f : B a.1 a.2.1 → k := fun c => z (PCDual.GZ.original ⟨a.1,a.2.1,c⟩)
    change (b a.1 a.2.1).repr ((b a.1 a.2.1).equivFun.symm f) a.2.2 = f a.2.2
    exact congrFun ((b a.1 a.2.1).equivFun.apply_symm_apply f) a.2.2
  · let f : B a.1 a.2.1 → k := fun c => z (PCDual.GZ.reverse ⟨a.1,a.2.1,c⟩)
    change eta a.1 a.2.1 ((eta a.1 a.2.1).symm ((b a.1 a.2.1).constr k f))
      (b a.1 a.2.1 a.2.2) = f a.2.2
    rw [LinearEquiv.apply_symm_apply, Module.Basis.constr_basis]
  · rfl

def vdBChosenFirstLetterEquiv :
    VdBChosenGeneratorBlocks k W V ≃ₗ[k] (Letter I (VdBChosenArrowIndex B) → k) :=
  LinearEquiv.ofBijective (vdBChosenFirstLetterArray b eta)
    ⟨Function.LeftInverse.injective (vdBChosenFirstLetterArray_inverse_left b eta),
      Function.RightInverse.surjective (vdBChosenFirstLetterArray_inverse_right b eta)⟩

theorem vdBChosenFirstLetterEquiv_symm_read (z : Letter I (VdBChosenArrowIndex B) → k) :
    (vdBChosenFirstLetterEquiv b eta).symm z = vdBChosenFirstLetterArrayInverse b eta z := by
  apply (vdBChosenFirstLetterEquiv b eta).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (vdBChosenFirstLetterArray_inverse_right b eta z).symm

#print axioms vdBChosenFirstLetterArray_inverse_left
#print axioms vdBChosenFirstLetterArray_inverse_right
#print axioms vdBChosenFirstLetterEquiv_symm_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
