import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedEntry31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldParityLinear31

/-! The actual graded Fold correspondence is linear in the original
finite matrix entry spaces, not merely on closed degree zero arrows. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {A B : KoszulBounded31 F}
variable (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
  (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))

theorem foldFramedBlock_add31 {n : ℤ} (f g : Homogeneous A.base B.base n)
    (p q : ℤ) (h : q%2=(p+n)%2) :
    foldFramedBlock31 hA hB (f+g) p q h =
      foldFramedBlock31 hA hB f p q h + foldFramedBlock31 hA hB g p q h := by
  unfold foldFramedBlock31
  rw [foldParityRangeHom_add31]
  exact (LinearMap.toMatrix (foldFramedBasis31 A hA p) (foldFramedBasis31 B hB q)).map_add _ _

theorem foldFramedBlock_smul31 {n : ℤ} (a : P k I) (f : Homogeneous A.base B.base n)
    (p q : ℤ) (h : q%2=(p+n)%2) :
    foldFramedBlock31 hA hB (a • f) p q h =
      a • foldFramedBlock31 hA hB f p q h := by
  unfold foldFramedBlock31
  rw [foldParityRangeHom_smul31]
  exact (LinearMap.toMatrix (foldFramedBasis31 A hA p) (foldFramedBasis31 B hB q)).map_smul _ _

theorem foldFramedRaw_add31 {n : ℤ} (f g : Homogeneous A.base B.base n) :
    foldFramedRaw31 hA hB (f+g) = foldFramedRaw31 hA hB f + foldFramedRaw31 hA hB g := by
  by_cases hn : n%2=0
  · rw [foldFramedRaw_even31 hA hB (f+g) hn, foldFramedRaw_even31 hA hB f hn,
      foldFramedRaw_even31 hA hB g hn, foldFramedBlock_add31,foldFramedBlock_add31]
    apply Matrix.ext
    intro i j
    rcases i with (i|i) <;> rcases j with (j|j)
    · rfl
    · exact (zero_add (0 : P k I)).symm
    · exact (zero_add (0 : P k I)).symm
    · rfl
  · rw [foldFramedRaw_odd31 hA hB (f+g) hn, foldFramedRaw_odd31 hA hB f hn,
      foldFramedRaw_odd31 hA hB g hn, foldFramedBlock_add31,foldFramedBlock_add31]
    apply Matrix.ext
    intro i j
    rcases i with (i|i) <;> rcases j with (j|j)
    · exact (zero_add (0 : P k I)).symm
    · rfl
    · rfl
    · exact (zero_add (0 : P k I)).symm

theorem foldFramedRaw_smul31 {n : ℤ} (a : P k I) (f : Homogeneous A.base B.base n) :
    foldFramedRaw31 hA hB (a • f) = a • foldFramedRaw31 hA hB f := by
  by_cases hn : n%2=0
  · rw [foldFramedRaw_even31 hA hB (a • f) hn, foldFramedRaw_even31 hA hB f hn,
      foldFramedBlock_smul31,foldFramedBlock_smul31]
    apply Matrix.ext
    intro i j
    rcases i with (i|i) <;> rcases j with (j|j)
    · rfl
    · exact (smul_zero a : a • (0 : P k I) = 0).symm
    · exact (smul_zero a : a • (0 : P k I) = 0).symm
    · rfl
  · rw [foldFramedRaw_odd31 hA hB (a • f) hn, foldFramedRaw_odd31 hA hB f hn,
      foldFramedBlock_smul31,foldFramedBlock_smul31]
    apply Matrix.ext
    intro i j
    rcases i with (i|i) <;> rcases j with (j|j)
    · exact (smul_zero a : a • (0 : P k I) = 0).symm
    · rfl
    · rfl
    · exact (smul_zero a : a • (0 : P k I) = 0).symm

def foldFramedEntryLinear31 (n : ℤ) :
    Homogeneous A.base B.base n →ₗ[P k I]
      (foldFramedFactor31 A hA).size.entries (foldFramedFactor31 B hB).size (P k I) n where
  toFun := foldFramedEntry31 hA hB
  map_add' f g := Subtype.ext (foldFramedRaw_add31 hA hB f g)
  map_smul' a f := Subtype.ext (foldFramedRaw_smul31 hA hB a f)

#print axioms foldFramedBlock_add31
#print axioms foldFramedBlock_smul31
#print axioms foldFramedRaw_add31
#print axioms foldFramedRaw_smul31
#print axioms foldFramedEntryLinear31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
