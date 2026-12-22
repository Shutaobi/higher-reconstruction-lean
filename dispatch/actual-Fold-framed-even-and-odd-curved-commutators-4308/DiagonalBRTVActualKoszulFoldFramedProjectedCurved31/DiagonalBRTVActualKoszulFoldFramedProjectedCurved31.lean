import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedProjectedEvenOps31

/-! Exact commutator tests for the framed even inverse and the framed
odd witnesses, in the original signed native Fold conventions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

variable {A B : KoszulBounded31 F}
variable (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
  (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))

theorem foldFramedEvenDCommute_block31 (f : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B)
    (hf : (foldTotalCurved31 B).comp f = f.comp (foldTotalCurved31 A))
    (p q : ℤ) (j : q%2=(p+1)%2)
    (h : (foldParityProject31 B p).comp f = f.comp (foldParityProject31 A p)) :
    foldFramedDBlock31 B hB p q j * foldFramedProjectedBlock31 hA hB f p p =
      foldFramedProjectedBlock31 hA hB f q q * foldFramedDBlock31 A hA p q j := by
  rw [← foldFramedProjectedBlock_D31 hB p q j,← foldFramedProjectedBlock_D31 hA p q j,
    ← foldFramedProjectedBlock_comp31 hA hB hB f (foldTotalCurved31 B) p p q h,
    ← foldFramedProjectedBlock_comp31 hA hA hB (foldTotalCurved31 A) f p q q
      (foldParityProject_curved31 A p q j),hf]

theorem foldFramedEvenDCommute31 (f : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B)
    (hf : (foldTotalCurved31 B).comp f = f.comp (foldTotalCurved31 A))
    (h₀ : (foldParityProject31 B 0).comp f = f.comp (foldParityProject31 A 0))
    (h₁ : (foldParityProject31 B 1).comp f = f.comp (foldParityProject31 A 1)) :
    (foldFramedFactor31 B hB).D * foldFramedEvenRaw31 hA hB f =
      foldFramedEvenRaw31 hA hB f * (foldFramedFactor31 A hA).D := by
  unfold foldFramedEvenRaw31
  rw [foldFramedFactor_dblocks31 A hA,foldFramedFactor_dblocks31 B hB,
    Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
  rw [foldFramedEvenDCommute_block31 hA hB f hf 0 1 (by decide) h₀,
    foldFramedEvenDCommute_block31 hA hB f hf 1 0 (by decide) h₁]

theorem foldFramedOddContract_block31 (H S : Module.End (P k I) (foldTotalCarrier31 A))
    (hH : foldTotalCurved31 A * H + H * foldTotalCurved31 A = S)
    (p q : ℤ) (j : q%2=(p+1)%2) (i : p%2=(q+1)%2)
    (h : (foldParityProject31 A q).comp H = H.comp (foldParityProject31 A p)) :
    foldFramedDBlock31 A hA q p i * foldFramedProjectedBlock31 hA hA H p q +
      foldFramedProjectedBlock31 hA hA H q p * foldFramedDBlock31 A hA p q j =
        foldFramedProjectedBlock31 hA hA S p p := by
  rw [← foldFramedProjectedBlock_D31 hA q p i,← foldFramedProjectedBlock_D31 hA p q j,
    ← foldFramedProjectedBlock_comp31 hA hA hA H (foldTotalCurved31 A) p q p h,
    ← foldFramedProjectedBlock_comp31 hA hA hA (foldTotalCurved31 A) H p q p
      (foldParityProject_curved31 A p q j),← foldFramedProjectedBlock_add31]
  exact congrArg (fun x : Module.End (P k I) (foldTotalCarrier31 A) => foldFramedProjectedBlock31 hA hA x p p) hH

private theorem foldProjectedBlocks_add31 {R X Y Z W : Type*} [Add R]
    (a a' : Matrix X Z R) (b b' : Matrix X W R)
    (c c' : Matrix Y Z R) (d d' : Matrix Y W R) :
    Matrix.fromBlocks a b c d + Matrix.fromBlocks a' b' c' d' =
      Matrix.fromBlocks (a+a') (b+b') (c+c') (d+d') := by
  apply Matrix.ext
  intro i j
  rcases i with (i|i) <;> rcases j with (j|j) <;> rfl

theorem foldFramedOddContract31 (H S : Module.End (P k I) (foldTotalCarrier31 A))
    (hH : foldTotalCurved31 A * H + H * foldTotalCurved31 A = S)
    (h₀ : (foldParityProject31 A 1).comp H = H.comp (foldParityProject31 A 0))
    (h₁ : (foldParityProject31 A 0).comp H = H.comp (foldParityProject31 A 1)) :
    (foldFramedFactor31 A hA).D * foldFramedOddRaw31 hA hA H +
      foldFramedOddRaw31 hA hA H * (foldFramedFactor31 A hA).D = foldFramedEvenRaw31 hA hA S := by
  unfold foldFramedOddRaw31 foldFramedEvenRaw31
  rw [foldFramedFactor_dblocks31 A hA,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply,foldProjectedBlocks_add31]
  simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
  rw [foldFramedOddContract_block31 hA H S hH 0 1 (by decide) (by decide) h₀,
    foldFramedOddContract_block31 hA H S hH 1 0 (by decide) (by decide) h₁]

#print axioms foldFramedEvenDCommute_block31
#print axioms foldFramedEvenDCommute31
#print axioms foldFramedOddContract_block31
#print axioms foldFramedOddContract31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
