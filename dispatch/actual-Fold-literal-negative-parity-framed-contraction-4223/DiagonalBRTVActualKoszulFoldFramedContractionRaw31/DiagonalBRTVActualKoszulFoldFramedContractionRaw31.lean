import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedContractionBlocks31

/-! Actual odd matrices of the native contraction and the exact
same-factor two-sided commutator with the original folded D. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable (A : KoszulBounded31 F) (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))

def foldFramedProjectedHRaw31 (G : Module.End (P k I) (foldTotalCarrier31 A)) :
    Matrix (foldFramedFactor31 A hA).size.idx (foldFramedFactor31 A hA).size.idx (P k I) :=
  Matrix.fromBlocks 0 (foldFramedProjectedHBlock31 A hA G 1 0)
    (foldFramedProjectedHBlock31 A hA G 0 1) 0

theorem foldFramedProjectedHRaw_grade31 (G : Module.End (P k I) (foldTotalCarrier31 A)) :
    foldFramedProjectedHRaw31 A hA G ∈ (foldFramedFactor31 A hA).size.entries
      (foldFramedFactor31 A hA).size (P k I) (-1) := by
  apply (Z2.Shape.parity _ _ _ _ _).mpr
  rintro (i|i) (j|j) h
  · rfl
  · exact (h (by change ((-1 : ℤ)+0)%2=(1 : ℤ)%2; decide)).elim
  · exact (h (by change ((-1 : ℤ)+1)%2=(0 : ℤ)%2; decide)).elim
  · rfl

private theorem foldFramedFromBlocks_add31 {R X Y Z W : Type*} [Add R]
    (a a' : Matrix X Z R) (b b' : Matrix X W R)
    (c c' : Matrix Y Z R) (d d' : Matrix Y W R) :
    Matrix.fromBlocks a b c d + Matrix.fromBlocks a' b' c' d' =
      Matrix.fromBlocks (a+a') (b+b') (c+c') (d+d') := by
  apply Matrix.ext
  intro i j
  rcases i with (i|i) <;> rcases j with (j|j) <;> rfl

open scoped Classical in
theorem foldFramedProjectedHRaw_contract31 (G : Module.End (P k I) (foldTotalCarrier31 A))
    (hG : foldTotalCurved31 A * G + G * foldTotalCurved31 A = 1) :
    (foldFramedFactor31 A hA).D * foldFramedProjectedHRaw31 A hA G +
        foldFramedProjectedHRaw31 A hA G * (foldFramedFactor31 A hA).D = 1 := by
  rw [foldFramedFactor_dblocks31,foldFramedProjectedHRaw31,
    Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply,foldFramedFromBlocks_add31]
  simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
  rw [foldFramedProjectedHBlock_contract31 A hA G hG 0 1 (by decide) (by decide),
    foldFramedProjectedHBlock_contract31 A hA G hG 1 0 (by decide) (by decide)]
  apply Matrix.ext
  intro i j
  rcases i with (i|i) <;> rcases j with (j|j)
  · by_cases h : i=j <;> simp [Matrix.one_apply,h]
  · simp
  · simp
  · by_cases h : i=j <;> simp [Matrix.one_apply,h]

#print axioms foldFramedProjectedHRaw_grade31
#print axioms foldFramedProjectedHRaw_contract31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
