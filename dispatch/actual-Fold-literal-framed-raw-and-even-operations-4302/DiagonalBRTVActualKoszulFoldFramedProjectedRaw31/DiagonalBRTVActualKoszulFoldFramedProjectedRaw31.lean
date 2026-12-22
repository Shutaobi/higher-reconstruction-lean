import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedProjectedMap31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedUnit31

/-! The true projected degree-zero and degree-minus-one entries on the
same finite original frames, including the chosen strict f readback. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {A B C : KoszulBounded31 F}
variable (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
  (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))
  (hC : ∀ i, Module.Projective (P k I) (C.base.cochain.X i))

def foldFramedEvenRaw31 (f : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B) :
    Matrix (foldFramedFactor31 B hB).size.idx (foldFramedFactor31 A hA).size.idx (P k I) :=
  Matrix.fromBlocks (foldFramedProjectedBlock31 hA hB f 0 0) 0 0 (foldFramedProjectedBlock31 hA hB f 1 1)

def foldFramedOddRaw31 (f : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B) :
    Matrix (foldFramedFactor31 B hB).size.idx (foldFramedFactor31 A hA).size.idx (P k I) :=
  Matrix.fromBlocks 0 (foldFramedProjectedBlock31 hA hB f 1 0) (foldFramedProjectedBlock31 hA hB f 0 1) 0

theorem foldFramedEvenRaw_grade31 (f : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B) :
    foldFramedEvenRaw31 hA hB f ∈
      (foldFramedFactor31 A hA).size.entries (foldFramedFactor31 B hB).size (P k I) 0 := by
  apply (Z2.Shape.parity _ _ _ _ _).mpr
  rintro (i|i) (j|j) h
  · exact (h (by change ((0 : ℤ)+0)%2=(0 : ℤ)%2; decide)).elim
  · rfl
  · rfl
  · exact (h (by change ((0 : ℤ)+1)%2=(1 : ℤ)%2; decide)).elim

theorem foldFramedOddRaw_grade31 (f : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B) :
    foldFramedOddRaw31 hA hB f ∈
      (foldFramedFactor31 A hA).size.entries (foldFramedFactor31 B hB).size (P k I) (-1) := by
  apply (Z2.Shape.parity _ _ _ _ _).mpr
  rintro (i|i) (j|j) h
  · rfl
  · exact (h (by change ((-1 : ℤ)+0)%2=(1 : ℤ)%2; decide)).elim
  · exact (h (by change ((-1 : ℤ)+1)%2=(0 : ℤ)%2; decide)).elim
  · rfl

theorem foldFramedEvenRaw_strict31 (f : A ⟶ B) :
    foldFramedEvenRaw31 hA hB (foldTotalMap31 f) =
      foldFramedRaw31 hA hB (ofChain (A:=A.base) (B:=B.base) f.val).val := by
  rw [foldFramedRaw_even31 hA hB _ (by decide)]
  unfold foldFramedEvenRaw31
  rw [foldFramedProjectedBlock_strictZero31,foldFramedProjectedBlock_strictZero31]

open scoped Classical in
theorem foldFramedEvenRaw_id31 :
    foldFramedEvenRaw31 hA hA (LinearMap.id : Module.End (P k I) (foldTotalCarrier31 A)) = 1 := by
  have h := (foldFramedEvenRaw_strict31 hA hA (𝟙 A)).trans (foldFramedRaw_id31 A hA)
  rw [foldTotalMap_id31] at h
  exact h

#print axioms foldFramedEvenRaw_grade31
#print axioms foldFramedOddRaw_grade31
#print axioms foldFramedEvenRaw_strict31
#print axioms foldFramedEvenRaw_id31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
