import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthOneEtaPreimage21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFiniteGradedLengthPeel21

/-! A cycle of the actual normalized cochain complex is represented,
modulo an actual old cobar boundary, by the same singleton eta chain.
Only the stated local lowering input is assumed. This is not
pointwise surjectivity on cocycles or an eta quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobEta_cycles_modBoundary_surj21 (st : StrictMinimal (susp J) u m) (i : ℤ)
    (peel : normalizedCobSingleGradedLengthPeel21 u st i)
    (x : normalizedCobIntegralPiece21 k u i)
    (hx : (normalizedCobGradedCochain21 u st).d i x = 0) :
    ∃ y : (zeroCode k (susp J)).X i, (zeroCode k (susp J)).d i y = 0 ∧
      ∃ b : normalizedCobIntegralPiece21 k u (i-1),
        x.val-((normalizedCobEta21 u st).app i y).val = normalizedCobDifferential21 u st b.val := by
  have hd : normalizedCobDifferential21 u st x.val = 0 :=
    (normalizedCobGradedCochain_read21 u st i x).symm.trans
      (congrArg (fun z : normalizedCobIntegralPiece21 k u (i+1) => z.val) hx)
  have hl : normalizedCobDifferential21 u st x.val ∈ normalizedCobLengthAtMost21 k u 1 := by
    rw [hd]
    exact (normalizedCobLengthAtMost21 k u 1).zero_mem
  obtain ⟨z,hz,b,hb,_⟩ := normalizedCobGradedLengthPeel_toOne21 u st i peel x hl
  obtain ⟨y,hy⟩ := normalizedCobLengthOneEta_preimage21 u st i z hz
  refine ⟨y,rfl,b,?_⟩
  rw [hy]
  exact hb

#print axioms normalizedCobEta_cycles_modBoundary_surj21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
