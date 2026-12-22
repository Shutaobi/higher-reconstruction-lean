import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedProjectedRaw31

/-! Exact original matrix algebra for even whole Fold maps. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {A B C : KoszulBounded31 F}
variable (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
  (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))
  (hC : ∀ i, Module.Projective (P k I) (C.base.cochain.X i))

theorem foldFramedEvenRaw_sub31 (f g : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B) :
    foldFramedEvenRaw31 hA hB (f-g) =
      foldFramedEvenRaw31 hA hB f - foldFramedEvenRaw31 hA hB g := by
  unfold foldFramedEvenRaw31
  rw [foldFramedProjectedBlock_sub31,foldFramedProjectedBlock_sub31]
  apply Matrix.ext
  intro i j
  rcases i with (i|i) <;> rcases j with (j|j)
  · rfl
  · exact (sub_zero (0 : P k I)).symm
  · exact (sub_zero (0 : P k I)).symm
  · rfl

theorem foldFramedEvenRaw_comp31
    (f : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B)
    (g : foldTotalCarrier31 B →ₗ[P k I] foldTotalCarrier31 C)
    (hf₀ : (foldParityProject31 B 0).comp f = f.comp (foldParityProject31 A 0))
    (hf₁ : (foldParityProject31 B 1).comp f = f.comp (foldParityProject31 A 1)) :
    foldFramedEvenRaw31 hA hC (g.comp f) =
      foldFramedEvenRaw31 hB hC g * foldFramedEvenRaw31 hA hB f := by
  unfold foldFramedEvenRaw31
  rw [Matrix.fromBlocks_multiply,
    foldFramedProjectedBlock_comp31 hA hB hC f g 0 0 0 hf₀,
    foldFramedProjectedBlock_comp31 hA hB hC f g 1 1 1 hf₁]
  simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]

#print axioms foldFramedEvenRaw_sub31
#print axioms foldFramedEvenRaw_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
