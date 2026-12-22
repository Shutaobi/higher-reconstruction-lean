import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarEtaInjective21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthOneEtaPreimage21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFiniteGradedLengthPeel21

/-! The injectivity half for the same graded eta, conditional on the
explicit local peel in the degree of the actual boundary primitive.
We replace that primitive by one in F_1 without changing its d;
being an eta image, the new primitive is closed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobEtaLinear_lengthOne21 (x : Letters k (Sigma J)) :
    normalizedCobEtaLinear21 k u x ∈ normalizedCobLengthAtMost21 k u 1 := by
  let f : Sigma J → NormalizedBlockAlgebra21 k u := fun a => projectedCobOneBlock21 (k:=k) u [a]
  have he : normalizedCobEtaLinear21 k u = Finsupp.linearCombination k f := by
    apply Finsupp.lhom_ext
    intro a r
    rw [normalizedCobEtaLinear_single21,Finsupp.linearCombination_single]
  rw [he]
  apply BarTriangular.combination_mem
  intro a _
  exact normalizedCobLengthAtMost_projectedBlock21 u [a] (le_rfl : (1:ℕ) ≤ 1)

theorem normalizedCobEta_boundary_forces_zero21 (st : StrictMinimal (susp J) u m) (i : ℤ)
    (peel : normalizedCobSingleGradedLengthPeel21 u st (i-1))
    (x : (zeroCode k (susp J)).X i) (b : normalizedCobIntegralPiece21 k u (i-1))
    (hb : ((normalizedCobEta21 u st).app i x).val = normalizedCobDifferential21 u st b.val) :
    x = 0 := by
  have hF : normalizedCobDifferential21 u st b.val ∈ normalizedCobLengthAtMost21 k u 1 := by
    rw [← hb]
    exact normalizedCobEtaLinear_lengthOne21 u x.val
  obtain ⟨z,hz,_,_,hdz⟩ := normalizedCobGradedLengthPeel_toOne21 u st (i-1) peel b hF
  obtain ⟨y,hy⟩ := normalizedCobLengthOneEta_preimage21 u st (i-1) z hz
  have hval : z.val = normalizedCobEtaLinear21 k u y.val :=
    (congrArg (fun a : normalizedCobIntegralPiece21 k u (i-1) => a.val) hy).symm.trans
      (normalizedCobEtaAt_read21 u st (i-1) y)
  have hzero : normalizedCobDifferential21 u st z.val = 0 :=
    (congrArg (normalizedCobDifferential21 u st) hval).trans
      (LinearMap.congr_fun (normalizedCobEtaLinear_closed21 u st) y.val)
  have hη : (normalizedCobEta21 u st).app i x = 0 :=
    Subtype.ext (hb.trans (hdz.symm.trans hzero))
  apply normalizedCobEtaAt_injective21 u st i
  rw [hη,map_zero]

#print axioms normalizedCobEtaLinear_lengthOne21
#print axioms normalizedCobEta_boundary_forces_zero21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
