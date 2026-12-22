import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarDifferentialDegree21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarSquare21

/-! The actual square-zero read under the inclusion of the integral
piece, independently of bundling it into a native cochain complex. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobGradedDifferential_square21 (st : StrictMinimal (susp J) u m)
    (n : ℤ) (x : normalizedCobIntegralPiece21 k u n) :
    normalizedCobGradedDifferential21 u st (n+1) (normalizedCobGradedDifferential21 u st n x) = 0 := by
  let y : normalizedCobIntegralPiece21 k u (n+1) :=
    normalizedCobGradedDifferential21 u st n x
  let z : normalizedCobIntegralPiece21 k u ((n+1)+1) :=
    normalizedCobGradedDifferential21 u st (n+1) y
  let d : NormalizedBlockAlgebra21 k u →ₗ[k] NormalizedBlockAlgebra21 k u :=
    normalizedCobDifferential21 u st
  have hy : y.val = d x.val := normalizedCobGradedDifferential_read21 u st n x
  have hz : z.val = d y.val := normalizedCobGradedDifferential_read21 u st (n+1) y
  have he : d y.val = 0 :=
    (congrArg (fun a : NormalizedBlockAlgebra21 k u => d a) hy).trans
      (normalizedCobDifferential_square_apply21 u st x.val)
  exact Subtype.ext (show z.val = (0 : NormalizedBlockAlgebra21 k u) from hz.trans he)

#print axioms normalizedCobGradedDifferential_square21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
