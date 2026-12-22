import HigherReconstruction.DiagonalTowerComplex
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarGradedSquare21

/-! Bundle the same integral pieces and the checked restriction of the
same differential in the original native cochain interface. The carrier
instances are inferred on an abstract ambient module, and instantiated
without replacing the original grading. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

private def submoduleCochain21 {V : Type} [AddCommGroup V] [Module k V]
    (P : ℤ → Submodule k V) (d : ∀ n : ℤ, ↥(P n) →ₗ[k] ↥(P (n+1)))
    (dd : ∀ n (x : P n), d (n+1) (d n x) = 0) :
    DiagonalTower.Cochain k where
  X n := ↥(P n)
  group n := inferInstanceAs (AddCommGroup ↥(P n))
  module n := inferInstanceAs (Module k ↥(P n))
  d := d
  dd := dd

def normalizedCobGradedCochain21 (st : StrictMinimal (susp J) u m) :
    DiagonalTower.Cochain k :=
  submoduleCochain21 (normalizedCobIntegralPiece21 k u)
    (normalizedCobGradedDifferential21 u st) (normalizedCobGradedDifferential_square21 u st)

theorem normalizedCobGradedCochain_read21 (st : StrictMinimal (susp J) u m)
    (n : ℤ) (x : normalizedCobIntegralPiece21 k u n) :
    ((normalizedCobGradedCochain21 u st).d n x).val =
      normalizedCobDifferential21 u st x.val :=
  normalizedCobGradedDifferential_read21 u st n x

#print axioms normalizedCobGradedCochain21
#print axioms normalizedCobGradedCochain_read21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
