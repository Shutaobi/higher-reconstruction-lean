import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedObject31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldParityHom31

/-! The entries of every integer-degree native Fold map in the actual
framed finite matrices, with its true four parity blocks. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {A B : KoszulBounded31 F}
variable (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
  (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))

def foldFramedBlock31 {n : ℤ} (f : Homogeneous A.base B.base n)
    (p q : ℤ) (h : q%2=(p+n)%2) :
    Matrix (foldFramedIndex31 B q) (foldFramedIndex31 A p) (P k I) :=
  LinearMap.toMatrix (foldFramedBasis31 A hA p) (foldFramedBasis31 B hB q)
    (foldParityRangeHom31 f p q h)

def foldFramedRaw31 {n : ℤ} (f : Homogeneous A.base B.base n) :
    Matrix ((foldFramedFactor31 B hB).size.idx) ((foldFramedFactor31 A hA).size.idx) (P k I) :=
  if hn : n % 2 = 0 then
    Matrix.fromBlocks (foldFramedBlock31 hA hB f 0 0 (by omega)) 0 0
      (foldFramedBlock31 hA hB f 1 1 (by omega))
  else Matrix.fromBlocks 0 (foldFramedBlock31 hA hB f 1 0 (by omega))
    (foldFramedBlock31 hA hB f 0 1 (by omega)) 0

theorem foldFramedRaw_even31 {n : ℤ} (f : Homogeneous A.base B.base n) (hn : n%2=0) :
    foldFramedRaw31 hA hB f =
      Matrix.fromBlocks (foldFramedBlock31 hA hB f 0 0 (by omega)) 0 0
        (foldFramedBlock31 hA hB f 1 1 (by omega)) :=
  dif_pos hn

theorem foldFramedRaw_odd31 {n : ℤ} (f : Homogeneous A.base B.base n) (hn : n%2≠0) :
    foldFramedRaw31 hA hB f =
      Matrix.fromBlocks 0 (foldFramedBlock31 hA hB f 1 0 (by omega))
        (foldFramedBlock31 hA hB f 0 1 (by omega)) 0 :=
  dif_neg hn

#print axioms foldFramedBlock31
#print axioms foldFramedRaw31
#print axioms foldFramedRaw_even31
#print axioms foldFramedRaw_odd31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
