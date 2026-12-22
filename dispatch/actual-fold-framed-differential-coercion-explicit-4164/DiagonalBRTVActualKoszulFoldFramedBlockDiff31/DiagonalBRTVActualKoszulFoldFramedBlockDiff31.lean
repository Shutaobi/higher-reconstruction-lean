import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedEntry31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldParityDiffAt31

/-! Read the true native differential in one specified framed parity block. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {A B : KoszulBounded31 F}
variable (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
  (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))

def foldFramedDBlock31 (A : KoszulBounded31 F)
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
    (p q : ℤ) (e : q%2=(p+1)%2) :
    Matrix (foldFramedIndex31 A q) (foldFramedIndex31 A p) (P k I) :=
  LinearMap.toMatrix (foldFramedBasis31 A hA p) (foldFramedBasis31 A hA q)
    (foldParityRangeD31 A p q e)

theorem foldFramedBlock_curved31 {n : ℤ} {f : Homogeneous A.base B.base n}
    (hf : f ∈ actualKoszulCohsHom31 A B n) (p q s t : ℤ)
    (hF : q%2=(p+n)%2) (hDB : t%2=(q+1)%2) (hDA : s%2=(p+1)%2)
    (hG : t%2=(s+n)%2) (hEnd : t%2=(p+(n+1))%2) :
    foldFramedBlock31 hA hB (delta n f) p t hEnd =
      foldFramedDBlock31 B hB q t hDB * foldFramedBlock31 hA hB f p q hF -
      degreeSign (P k I) n •
        (foldFramedBlock31 hA hB f s t hG * foldFramedDBlock31 A hA p s hDA) := by
  unfold foldFramedBlock31 foldFramedDBlock31
  rw [foldParityRangeHom_curvedAt31 hf p q s t hF hDB hDA hG hEnd]
  let T := (LinearMap.toMatrix (foldFramedBasis31 A hA p) (foldFramedBasis31 B hB t)).toLinearMap
  let U := (foldParityRangeD31 B q t hDB).comp (foldParityRangeHom31 f p q hF)
  let V := (foldParityRangeHom31 f s t hG).comp (foldParityRangeD31 A p s hDA)
  change T (U - degreeSign (P k I) n • V) = _
  calc
    T (U - degreeSign (P k I) n • V) = T U - T (degreeSign (P k I) n • V) := map_sub T U (degreeSign (P k I) n • V)
    _ = T U - degreeSign (P k I) n • T V :=
      congrArg (fun W => T U - W) (T.map_smul _ _)
    _ = _ := by
      change (LinearMap.toMatrix (foldFramedBasis31 A hA p) (foldFramedBasis31 B hB t)) U -
        degreeSign (P k I) n • (LinearMap.toMatrix (foldFramedBasis31 A hA p)
          (foldFramedBasis31 B hB t)) V = _
      dsimp only [U,V]
      rw [LinearMap.toMatrix_comp (foldFramedBasis31 A hA p) (foldFramedBasis31 B hB q)
          (foldFramedBasis31 B hB t),
        LinearMap.toMatrix_comp (foldFramedBasis31 A hA p) (foldFramedBasis31 A hA s)
          (foldFramedBasis31 B hB t)]

theorem foldFramedFactor_dblocks31 (A : KoszulBounded31 F)
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i)) :
    (foldFramedFactor31 A hA).D =
      Matrix.fromBlocks 0 (foldFramedDBlock31 A hA 1 0 (by decide))
        (foldFramedDBlock31 A hA 0 1 (by decide)) 0 := by
  rw [foldFramedFactor_blocks31]
  unfold Z2.FiniteMF.blocks
  apply Matrix.ext
  intro i j
  rcases i with (i|i) <;> rcases j with (j|j)
  · rfl
  · simp only [Matrix.fromBlocks_apply₁₂, foldFramedDBlock31, LinearMap.toMatrix_apply, foldTotalFiniteMF31]
  · simp only [Matrix.fromBlocks_apply₂₁, foldFramedDBlock31, LinearMap.toMatrix_apply, foldTotalFiniteMF31]
  · rfl

#print axioms foldFramedDBlock31
#print axioms foldFramedBlock_curved31
#print axioms foldFramedFactor_dblocks31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
