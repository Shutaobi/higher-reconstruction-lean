import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarDGA21

/-! Read the bundled dg algebra on each original integral piece and
through the original clean-word coordinates. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobDGA_piece21 (st : StrictMinimal (susp J) u m) (n : ℤ) :
    (normalizedCobDGA21 u st).c.X n = ↥(normalizedCobIntegralPiece21 k u n) :=
  rfl

def normalizedCobDGARead21 (st : StrictMinimal (susp J) u m) (n : ℤ) :
    (normalizedCobDGA21 u st).c.X n →ₗ[k] NormalizedBlockAlgebra21 k u :=
  (normalizedCobIntegralPiece21 k u n).subtype

theorem normalizedCobDGARead_d21 (st : StrictMinimal (susp J) u m) (n : ℤ)
    (x : (normalizedCobDGA21 u st).c.X n) :
    normalizedCobDGARead21 u st (n+1) ((normalizedCobDGA21 u st).c.d n x) =
      normalizedCobDifferential21 u st (normalizedCobDGARead21 u st n x) :=
  normalizedCobGradedCochain_read21 u st n x

theorem normalizedCobDGARead_unit21 (st : StrictMinimal (susp J) u m) :
    normalizedCobDGARead21 u st 0 (normalizedCobDGA21 u st).u = 1 :=
  normalizedCobGradedUnit_read21 u

theorem normalizedCobDGARead_mul21 (st : StrictMinimal (susp J) u m) {p q n : ℤ}
    (e : p+q=n) (x : (normalizedCobDGA21 u st).c.X p) (y : (normalizedCobDGA21 u st).c.X q) :
    normalizedCobDGARead21 u st n ((normalizedCobDGA21 u st).m e x y) =
      normalizedCobDGARead21 u st p x * normalizedCobDGARead21 u st q y :=
  normalizedCobGradedMul_read21 u e x y

theorem normalizedCobDGARead_cleanWord21 (st : StrictMinimal (susp J) u m)
    (bs : List (CleanBlock21 u)) :
    let n := degree normalizedCobCleanBlockDegree21 bs
    normalizedCobCleanWordCoordinates21 k u
      (normalizedCobDGARead21 u st n
        (⟨normalizedCobCleanWord21 k u bs,normalizedCobIntegralPiece_word21 u bs⟩ :
          normalizedCobIntegralPiece21 k u n)) = word bs :=
  normalizedCobCleanWordCoordinates_word21 u bs

#print axioms normalizedCobDGA_piece21
#print axioms normalizedCobDGARead_d21
#print axioms normalizedCobDGARead_unit21
#print axioms normalizedCobDGARead_mul21
#print axioms normalizedCobDGARead_cleanWord21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
