import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarBlockDifferentialDegree21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarFreeParityInduction21

/-! Literal degree-one differential on the ordered clean words of the
same normalized algebra. In each Leibniz step only the leading
generator's exact parity is used; the tail is the same clean word. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobParity_integralBlockRead21 (st : StrictMinimal (susp J) u m)
    (b : CleanBlock21 u) :
    normalizedCobParity21 u st (normalizedBlock21 (k:=k) u b.val) =
      koszulSign k (normalizedCobCleanBlockDegree21 b) • normalizedBlock21 (k:=k) u b.val := by
  change normalizedCobParity21 u st (normalizedBlockMk21 (k:=k) u (bareBlock21 k b.val)) = _
  rw [normalizedCobParity_mk21,rawCobParity_block21,map_smul]
  exact congrArg₂ (fun (n : ℤ) (a : NormalizedBlockAlgebra21 k u) => koszulSign k n • a)
    (show degree (susp J) b.val.val + 1 = normalizedCobCleanBlockDegree21 b from rfl)
    (show normalizedBlockMk21 (k:=k) u (bareBlock21 k b.val) =
      normalizedBlock21 (k:=k) u b.val from rfl)

theorem normalizedCobIntegralPiece_cleanBlock21 (b : CleanBlock21 u) :
    normalizedBlock21 (k:=k) u b.val ∈ normalizedCobIntegralPiece21 k u
      (normalizedCobCleanBlockDegree21 b) := by
  have e : normalizedCobCleanWord21 k u [b] = normalizedBlock21 (k:=k) u b.val := by
    change normalizedBlock21 (k:=k) u b.val * 1 = _
    rw [mul_one]
  have hd : degree (normalizedCobCleanBlockDegree21 (u:=u)) [b] = normalizedCobCleanBlockDegree21 b := by
    simp [degree]
  rw [← e,← hd]
  exact normalizedCobIntegralPiece_word21 u [b]

theorem normalizedCobDifferential_atOne21 (st : StrictMinimal (susp J) u m) :
    normalizedCobDifferential21 u st (1 : NormalizedBlockAlgebra21 k u) = 0 := by
  calc
    _ = normalizedCobDifferential21 u st (normalizedBlockMk21 (k:=k) u 1) :=
      congrArg (fun a : NormalizedBlockAlgebra21 k u => normalizedCobDifferential21 u st a)
        (map_one (normalizedBlockMk21 (k:=k) u)).symm
    _ = normalizedBlockMk21 (k:=k) u (rawCobDifferential21 m 1) :=
      normalizedCobDifferential_mk21 u st 1
    _ = 0 := by rw [rawCobDifferential_one21 m,map_zero]

theorem normalizedCobDifferential_cleanWordIntegral21 (st : StrictMinimal (susp J) u m)
    (bs : List (CleanBlock21 u)) :
    normalizedCobDifferential21 u st (normalizedCobCleanWord21 k u bs) ∈
      normalizedCobIntegralPiece21 k u (degree normalizedCobCleanBlockDegree21 bs + 1) := by
  induction bs with
  | nil =>
    change normalizedCobDifferential21 u st 1 ∈ normalizedCobIntegralPiece21 k u (0+1)
    rw [normalizedCobDifferential_atOne21]
    exact (normalizedCobIntegralPiece21 k u _).zero_mem
  | cons b bs ih =>
    let X := normalizedBlock21 (k:=k) u b.val
    let Y := normalizedCobCleanWord21 k u bs
    let i := normalizedCobCleanBlockDegree21 b
    let j := degree normalizedCobCleanBlockDegree21 bs
    have hx : normalizedCobDifferential21 u st X ∈ normalizedCobIntegralPiece21 k u (i+1) :=
      normalizedCobDifferential_integralBlock21 u st b.val
    have hy : Y ∈ normalizedCobIntegralPiece21 k u j := normalizedCobIntegralPiece_word21 u bs
    have hσ : normalizedCobParity21 u st X ∈ normalizedCobIntegralPiece21 k u i := by
      change normalizedCobParity21 u st (normalizedBlock21 (k:=k) u b.val) ∈ _
      rw [normalizedCobParity_integralBlockRead21]
      exact (normalizedCobIntegralPiece21 k u i).smul_mem _ (normalizedCobIntegralPiece_cleanBlock21 u b)
    have e : (i+1)+j = (i+j)+1 := by omega
    have e' : i+(j+1) = (i+j)+1 := (add_assoc _ _ _).symm
    change normalizedCobDifferential21 u st (X*Y) ∈ normalizedCobIntegralPiece21 k u (i+j+1)
    rw [normalizedCobDifferential_leibniz21]
    apply (normalizedCobIntegralPiece21 k u _).add_mem
    · rw [← e]
      exact normalizedCobIntegralPiece_mul21 u hx hy
    · rw [← e']
      exact normalizedCobIntegralPiece_mul21 u hσ ih

#print axioms normalizedCobParity_integralBlockRead21
#print axioms normalizedCobIntegralPiece_cleanBlock21
#print axioms normalizedCobDifferential_atOne21
#print axioms normalizedCobDifferential_cleanWordIntegral21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
