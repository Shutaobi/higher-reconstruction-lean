import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedBlockDiff31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldParityContraction31

/-! The true opposite-parity contraction in each actual finite basis. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable (A : KoszulBounded31 F) (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))

def foldFramedProjectedHBlock31 (G : Module.End (P k I) (foldTotalCarrier31 A)) (p q : ℤ) :
    Matrix (foldFramedIndex31 A q) (foldFramedIndex31 A p) (P k I) :=
  LinearMap.toMatrix (foldFramedBasis31 A hA p) (foldFramedBasis31 A hA q)
    (foldParityProjectedHomotopy31 A G p q)

theorem foldFramedProjectedHBlock_contract31 (G : Module.End (P k I) (foldTotalCarrier31 A))
    (hG : foldTotalCurved31 A * G + G * foldTotalCurved31 A = 1)
    (p q : ℤ) (e : p%2=(q+1)%2) (e' : q%2=(p+1)%2) :
    foldFramedDBlock31 A hA q p e * foldFramedProjectedHBlock31 A hA G p q +
      foldFramedProjectedHBlock31 A hA G q p * foldFramedDBlock31 A hA p q e' = 1 := by
  let bp := foldFramedBasis31 A hA p
  let bq := foldFramedBasis31 A hA q
  let D₁ := foldParityRangeD31 A q p e
  let D₀ := foldParityRangeD31 A p q e'
  let H₀ := foldParityProjectedHomotopy31 A G p q
  let H₁ := foldParityProjectedHomotopy31 A G q p
  change (LinearMap.toMatrix bq bp D₁)*(LinearMap.toMatrix bp bq H₀) +
    (LinearMap.toMatrix bq bp H₁)*(LinearMap.toMatrix bp bq D₀) = _
  rw [← LinearMap.toMatrix_comp bp bq bp, ← LinearMap.toMatrix_comp bp bq bp]
  calc
    LinearMap.toMatrix bp bp (D₁.comp H₀) + LinearMap.toMatrix bp bp (H₁.comp D₀) =
      LinearMap.toMatrix bp bp ((D₁.comp H₀)+(H₁.comp D₀)) :=
      ((LinearMap.toMatrix bp bp).map_add _ _).symm
    _ = 1 := by
      change LinearMap.toMatrix bp bp ((foldParityRangeD31 A q p e).comp
        (foldParityProjectedHomotopy31 A G p q) + (foldParityProjectedHomotopy31 A G q p).comp
          (foldParityRangeD31 A p q e')) = _
      rw [foldParityProjectedContraction31 A G hG p q e e',LinearMap.toMatrix_id]

#print axioms foldFramedProjectedHBlock31
#print axioms foldFramedProjectedHBlock_contract31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
