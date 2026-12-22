import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedBlockComp31
import HigherReconstruction.DiagonalBRTVActualKoszulHomRegrade31

/-! All-degree composition in the original framed finite matrix,
including the explicit source cohomological-degree transport. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {A B C : KoszulBounded31 F}
variable (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
  (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))
  (hC : ∀ i, Module.Projective (P k I) (C.base.cochain.X i))

theorem foldFramedRaw_comp31 {n m : ℤ} (f : Homogeneous A.base B.base n)
    (g : Homogeneous B.base C.base m) :
    foldFramedRaw31 hA hC (compose g f) = foldFramedRaw31 hB hC g * foldFramedRaw31 hA hB f := by
  by_cases hn : n%2=0
  · by_cases hm : m%2=0
    · rw [foldFramedRaw_even31 hA hC (compose g f) (by omega),
        foldFramedRaw_even31 hA hB f hn, foldFramedRaw_even31 hB hC g hm,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [foldFramedBlock_comp31 hA hB hC f g 0 0 0
        (by omega) (by omega) (by omega), foldFramedBlock_comp31 hA hB hC f g 1 1 1
        (by omega) (by omega) (by omega)]
    · rw [foldFramedRaw_odd31 hA hC (compose g f) (by omega),
        foldFramedRaw_even31 hA hB f hn, foldFramedRaw_odd31 hB hC g hm,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [foldFramedBlock_comp31 hA hB hC f g 1 1 0
        (by omega) (by omega) (by omega), foldFramedBlock_comp31 hA hB hC f g 0 0 1
        (by omega) (by omega) (by omega)]
  · by_cases hm : m%2=0
    · rw [foldFramedRaw_odd31 hA hC (compose g f) (by omega),
        foldFramedRaw_odd31 hA hB f hn, foldFramedRaw_even31 hB hC g hm,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [foldFramedBlock_comp31 hA hB hC f g 1 0 0
        (by omega) (by omega) (by omega), foldFramedBlock_comp31 hA hB hC f g 0 1 1
        (by omega) (by omega) (by omega)]
    · rw [foldFramedRaw_even31 hA hC (compose g f) (by omega),
        foldFramedRaw_odd31 hA hB f hn, foldFramedRaw_odd31 hB hC g hm,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [foldFramedBlock_comp31 hA hB hC f g 0 1 0
        (by omega) (by omega) (by omega), foldFramedBlock_comp31 hA hB hC f g 1 0 1
        (by omega) (by omega) (by omega)]

theorem foldFramedRaw_regrade31 {n m : ℤ} (e : n=m) (f : Homogeneous A.base B.base n) :
    foldFramedRaw31 hA hB (regrade e f) = foldFramedRaw31 hA hB f := by
  cases e
  rw [actualRegrade_self31]

#print axioms foldFramedRaw_comp31
#print axioms foldFramedRaw_regrade31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
