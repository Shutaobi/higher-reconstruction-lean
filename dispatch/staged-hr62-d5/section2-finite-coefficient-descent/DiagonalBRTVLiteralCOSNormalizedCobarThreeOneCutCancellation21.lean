import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarThreeOneCutRows21

/-! The two routes to the same all-cut three-letter word cancel in
the actual normalized algebra, leaving the original insertion terms. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobThreeOneCut_cancel21 (st : StrictMinimal (susp J) u m) (a b c : Sigma J) :
    normalizedCobDifferential21 u st
      (koszulSign k (susp J a+1) • normalizedCobThreeLeftCut21 k u a b c +
        koszulSign k (susp J a+susp J b+1) • normalizedCobThreeRightCut21 k u a b c) =
      koszulSign k (susp J a+1) •
        (koszulSign k (susp J a+1) •
          (projectedCobOneBlock21 (k:=k) u [a] * normalizedCobEtaLinear21 k u (m [b,c]))) +
        koszulSign k (susp J a+susp J b+1) •
          (normalizedCobEtaLinear21 k u (m [a,b]) * projectedCobOneBlock21 (k:=k) u [c]) := by
  let e : k := koszulSign k (susp J a+1)
  let f : k := koszulSign k (susp J a+susp J b+1)
  let Z := normalizedCobThreeBothCuts21 k u a b c
  let L := e • (projectedCobOneBlock21 (k:=k) u [a] * normalizedCobEtaLinear21 k u (m [b,c]))
  let R := normalizedCobEtaLinear21 k u (m [a,b]) * projectedCobOneBlock21 (k:=k) u [c]
  have h : e • (f • Z) = f • (e • Z) :=
    (smul_smul e f Z).trans ((congrArg (fun t : k => t • Z) (mul_comm e f)).trans (smul_smul f e Z).symm)
  calc
    _ = e • (L-f • Z) + f • (R+e • Z) := by
      rw [map_add,map_smul,map_smul,normalizedCobDifferential_threeLeftCut21,
        normalizedCobDifferential_threeRightCut21]
    _ = _ := by
      rw [smul_sub,smul_add,h]
      abel

#print axioms normalizedCobThreeOneCut_cancel21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
