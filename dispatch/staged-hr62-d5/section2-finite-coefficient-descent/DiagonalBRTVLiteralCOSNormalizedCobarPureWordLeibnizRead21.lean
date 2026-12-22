import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarGradedLeibniz21

/-! Read the already checked native graded Leibniz identity on the
leading block and the remaining ordered clean product. Both terms
are values in the original normalized quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobDifferential_cleanCons21 (st : StrictMinimal (susp J) u m)
    (b : CleanBlock21 u) (bs : List (CleanBlock21 u)) :
    normalizedCobDifferential21 u st (normalizedCobCleanWord21 k u (b::bs)) =
      normalizedCobDifferential21 u st (normalizedBlock21 (k:=k) u b.val) * normalizedCobCleanWord21 k u bs +
        DiagonalWeights.twist (normalizedCobCleanBlockDegree21 b)
          (normalizedBlock21 (k:=k) u b.val * normalizedCobDifferential21 u st (normalizedCobCleanWord21 k u bs)) := by
  let i := normalizedCobCleanBlockDegree21 b
  let j := degree normalizedCobCleanBlockDegree21 bs
  let x : normalizedCobIntegralPiece21 k u i :=
    ⟨normalizedBlock21 (k:=k) u b.val,normalizedCobIntegralPiece_cleanBlock21 u b⟩
  let y : normalizedCobIntegralPiece21 k u j :=
    ⟨normalizedCobCleanWord21 k u bs,normalizedCobIntegralPiece_word21 u bs⟩
  have h := congrArg (fun z : normalizedCobIntegralPiece21 k u ((i+j)+1) => z.val)
    (normalizedCobGradedCochain_leibniz21 u st (rfl : i+j=i+j) x y)
  simp only [Submodule.coe_add,normalizedCobGradedCochain_read21,
    normalizedCobGradedMul_read21,normalizedCobGradedTwist_read21] at h
  exact h

#print axioms normalizedCobDifferential_cleanCons21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
