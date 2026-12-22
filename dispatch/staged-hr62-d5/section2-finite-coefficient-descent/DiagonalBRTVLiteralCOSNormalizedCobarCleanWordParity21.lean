import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordDifferentialDegree21

/-! The original normalized parity on each ordered clean word is the
literal integer sign of that word's degree. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobParity_cleanWord21 (st : StrictMinimal (susp J) u m)
    (bs : List (CleanBlock21 u)) :
    normalizedCobParity21 u st (normalizedCobCleanWord21 k u bs) =
      koszulSign k (degree normalizedCobCleanBlockDegree21 bs) • normalizedCobCleanWord21 k u bs := by
  induction bs with
  | nil =>
    change normalizedCobParity21 u st 1 = koszulSign k 0 • 1
    rw [map_one,BarDesuspension.sign_zero,one_smul]
  | cons b bs ih =>
    let i := normalizedCobCleanBlockDegree21 b
    let j := degree normalizedCobCleanBlockDegree21 bs
    let x := normalizedBlock21 (k:=k) u b.val
    let y := normalizedCobCleanWord21 k u bs
    have hx : normalizedCobParity21 u st x = koszulSign k i • x :=
      normalizedCobParity_integralBlockRead21 u st b
    have hy : normalizedCobParity21 u st y = koszulSign k j • y := ih
    have hs : koszulSign k (i+j) = koszulSign k i * koszulSign k j := by rw [koszulSign_add]
    change normalizedCobParity21 u st (x*y) = koszulSign k (i+j) • (x*y)
    rw [map_mul,hx,hy,hs,smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]

#print axioms normalizedCobParity_cleanWord21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
