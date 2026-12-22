import HigherReconstruction.DiagonalTowerComplex
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarDifferentialDegree21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarSquare21

/-! The original normalized differential on its actual integral pieces
is the same square-zero differential as on the quotient algebra. This is
the native cochain complex used by `DiagonalDGA.Algebra`, without any new
grading, differential, or square-zero premise. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobGradedDifferential_square21 (st : StrictMinimal (susp J) u m)
    (n : ℤ) (x : normalizedCobIntegralPiece21 k u n) :
    normalizedCobGradedDifferential21 u st (n+1) (normalizedCobGradedDifferential21 u st n x) =
      0 := by
  apply Subtype.ext
  calc
    (normalizedCobGradedDifferential21 u st (n+1)
        (normalizedCobGradedDifferential21 u st n x)).val =
      normalizedCobDifferential21 u st (normalizedCobGradedDifferential21 u st n x).val :=
      normalizedCobGradedDifferential_read21 u st (n+1) (normalizedCobGradedDifferential21 u st n x)
    _ = normalizedCobDifferential21 u st (normalizedCobDifferential21 u st x.val) :=
      congrArg (fun a : NormalizedBlockAlgebra21 k u => normalizedCobDifferential21 u st a)
        (normalizedCobGradedDifferential_read21 u st n x)
    _ = 0 := normalizedCobDifferential_square_apply21 u st x.val

def normalizedCobGradedCochain21 (st : StrictMinimal (susp J) u m) :
    DiagonalTower.Cochain k where
  X n := ↥(normalizedCobIntegralPiece21 k u n)
  d n := normalizedCobGradedDifferential21 u st n
  dd n x := normalizedCobGradedDifferential_square21 u st n x

theorem normalizedCobGradedCochain_read21 (st : StrictMinimal (susp J) u m)
    (n : ℤ) (x : normalizedCobIntegralPiece21 k u n) :
    ((normalizedCobGradedCochain21 u st).d n x).val =
      normalizedCobDifferential21 u st x.val :=
  normalizedCobGradedDifferential_read21 u st n x

#print axioms normalizedCobGradedDifferential_square21
#print axioms normalizedCobGradedCochain21
#print axioms normalizedCobGradedCochain_read21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
