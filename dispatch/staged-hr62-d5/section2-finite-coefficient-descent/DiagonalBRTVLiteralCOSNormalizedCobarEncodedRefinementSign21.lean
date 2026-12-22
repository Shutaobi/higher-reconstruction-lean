import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarEarlierPrefixCount21

/-! At a genuine internal refinement of the actual clean list, the
mask sign reads the original Leibniz prefix and the local split
sign. This does not yet compare sums or any full filtration. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarCoderivation
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobEncodedRefinement_sign21 (L R : List (CleanBlock21 u)) (b v z : CleanBlock21 u)
    (hb : b.val.val = v.val.val++z.val.val) :
    normalizedCobMaskCutSign21 k (normalizedCobFlatten21 u (L++[b]++R))
      (normalizedCobEncodedMaskAt21 u (normalizedCobFlatten21 u (L++[b]++R)) (L++[b]++R))
      (normalizedCobRefinementIndex21 u L R b v z hb) =
      koszulSign k (degree normalizedCobCleanBlockDegree21 L + (degree (susp J) v.val.val+1)) := by
  unfold normalizedCobMaskCutSign21 normalizedCobMaskCutExponent21
  rw [normalizedCobRefinementIndex_read21 u L R b v z hb,
    normalizedCobEncodedEarlierPrefix_card21 u L R b v z hb]
  exact congrArg (koszulSign k)
    (normalizedCobCleanPrefix_splitExponent21 u L R b v.val.val z.val.val hb).symm

theorem normalizedCobEncodedRefinement_leibnizSign21 (L R : List (CleanBlock21 u)) (b v z : CleanBlock21 u)
    (hb : b.val.val = v.val.val++z.val.val) :
    normalizedCobMaskCutSign21 k (normalizedCobFlatten21 u (L++[b]++R))
      (normalizedCobEncodedMaskAt21 u (normalizedCobFlatten21 u (L++[b]++R)) (L++[b]++R))
      (normalizedCobRefinementIndex21 u L R b v z hb) =
      koszulSign k (degree normalizedCobCleanBlockDegree21 L) *
        (-koszulSign k (degree (susp J) v.val.val)) := by
  calc
    _ = koszulSign k (degree normalizedCobCleanBlockDegree21 L + (degree (susp J) v.val.val+1)) :=
      normalizedCobEncodedRefinement_sign21 u L R b v z hb
    _ = koszulSign k (degree normalizedCobCleanBlockDegree21 L) *
          koszulSign k (degree (susp J) v.val.val+1) := by rw [koszulSign_add]
    _ = _ := congrArg (fun r : k => koszulSign k (degree normalizedCobCleanBlockDegree21 L)*r)
      (BarDesuspension.neg_sign (degree (susp J) v.val.val)).symm

#print axioms normalizedCobEncodedRefinement_sign21
#print axioms normalizedCobEncodedRefinement_leibnizSign21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
