import HigherReconstruction.DiagonalBRTVActualLiteralFixedEntryPV31
import HigherReconstruction.DiagonalBRTVRaw

/-! The fixed-chart Raw assembly depends only on equivalence of
the already specified canonical literal cokernel functor. It does
not choose how that named comparison is established, or introduce
a new hypothesis on an unrelated equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
universe u v
variable {k I R : Type u} {J : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [IsLocalRing R] [Algebra k R]
variable (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
local notation "s₀" => Source.presentation A e
local notation "a₀" => Source.regular_fibre A nz
variable (hCokerEquiv : (actualSYReferenceLiteralCokerFunctor31 k (s₀) (a₀)).IsEquivalence)
local notation "S₀" => actualLiteralCanonicalSingularity31 k (s₀) (a₀) hCokerEquiv
set_option maxRecDepth 4300
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}

def actualFixedLiteralRaw31 (original : Presentation (S₀) Z K)
    (cones : Z.ConeConvention) : Source.Raw A e Z K where
  singular := S₀
  original := original
  orlov := actualLiteralCanonicalOrlov31 k (s₀) (a₀) hCokerEquiv
  coker := actualLiteralCanonicalOrlov_entry31 k (s₀) (a₀) hCokerEquiv
  pv := actualLiteralCanonicalKoszul31 k (s₀) (a₀) hCokerEquiv
  cones := cones

theorem actualFixedLiteralRaw_supported31 (original : Presentation (S₀) Z K)
    (cones : Z.ConeConvention) :
    Nonempty (Route A.normalized.chart.geometry (Z.full (L.thickOf K)).world.enhancement) :=
  (actualFixedLiteralRaw31 A e nz hCokerEquiv original cones).supported nz

#print axioms actualFixedLiteralRaw31
#print axioms actualFixedLiteralRaw_supported31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
