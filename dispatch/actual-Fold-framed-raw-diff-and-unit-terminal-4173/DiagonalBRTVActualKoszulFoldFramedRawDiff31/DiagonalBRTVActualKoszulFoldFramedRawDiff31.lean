import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedBlockDiff31
import HigherReconstruction.DiagonalBRTVEntryFormula

/-! Exact signed commutator of whole framed Fold matrices. The output
uses the same unrescaled integer entry spaces and signs as Z2.entry_d. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {A B : KoszulBounded31 F}
variable (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
  (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))

private theorem foldFramedFromBlocks_sub31 {R X Y Z W : Type*} [Sub R]
    (a a' : Matrix X Z R) (b b' : Matrix X W R)
    (c c' : Matrix Y Z R) (d d' : Matrix Y W R) :
    Matrix.fromBlocks a b c d - Matrix.fromBlocks a' b' c' d' =
      Matrix.fromBlocks (a-a') (b-b') (c-c') (d-d') := by
  apply Matrix.ext
  intro i j
  rcases i with (i|i) <;> rcases j with (j|j) <;> rfl

theorem foldFramedRaw_curved31 {n : ℤ} {f : Homogeneous A.base B.base n}
    (hf : f ∈ actualKoszulCohsHom31 A B n) :
    foldFramedRaw31 hA hB (delta n f) =
      (foldFramedFactor31 B hB).D * foldFramedRaw31 hA hB f -
        degreeSign (P k I) n • (foldFramedRaw31 hA hB f * (foldFramedFactor31 A hA).D) := by
  by_cases hn : n%2=0
  · rw [foldFramedRaw_odd31 hA hB (delta n f) (by omega), foldFramedRaw_even31 hA hB f hn,
      foldFramedFactor_dblocks31 A hA, foldFramedFactor_dblocks31 B hB,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [Matrix.fromBlocks_smul, foldFramedFromBlocks_sub31]
    simp only [smul_zero, sub_zero]
    rw [foldFramedBlock_curved31 hA hB hf 1 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      foldFramedBlock_curved31 hA hB hf 0 0 1 1 (by omega) (by omega) (by omega) (by omega) (by omega)]
  · rw [foldFramedRaw_even31 hA hB (delta n f) (by omega), foldFramedRaw_odd31 hA hB f hn,
      foldFramedFactor_dblocks31 A hA, foldFramedFactor_dblocks31 B hB,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [Matrix.fromBlocks_smul, foldFramedFromBlocks_sub31]
    simp only [smul_zero, sub_zero]
    rw [foldFramedBlock_curved31 hA hB hf 0 1 1 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      foldFramedBlock_curved31 hA hB hf 1 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem foldFramedRaw_curved_twist31 {n : ℤ} {f : Homogeneous A.base B.base n}
    (hf : f ∈ actualKoszulCohsHom31 A B n) :
    foldFramedRaw31 hA hB (delta n f) =
      (foldFramedFactor31 B hB).D * foldFramedRaw31 hA hB f -
        DiagonalWeights.twist n (foldFramedRaw31 hA hB f * (foldFramedFactor31 A hA).D) := by
  rw [foldFramedRaw_curved31 hA hB hf]
  by_cases hn : n%2=0 <;> simp [degreeSign,DiagonalWeights.twist,hn]

#print axioms foldFramedRaw_curved31
#print axioms foldFramedRaw_curved_twist31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
