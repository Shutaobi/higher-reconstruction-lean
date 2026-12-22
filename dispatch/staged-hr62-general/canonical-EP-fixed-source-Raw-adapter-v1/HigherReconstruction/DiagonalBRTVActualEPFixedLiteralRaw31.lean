import HigherReconstruction.DiagonalBRTVEPDirectNativeCokerFunctor31
import HigherReconstruction.DiagonalBRTVActualLiteralFixedEntryPV31
import HigherReconstruction.DiagonalBRTVRaw

/-! Assemble the original fixed-chart Source.Raw where the
singularity model is the genuine literal computation model. The
only remaining source-specific data are the actual original
Presentation (including its residue) and its cone convention.
This does not construct that presentation for arbitrary Z. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
universe u v
variable {k I R : Type u} {J : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [IsLocalRing R] [Algebra k R]
variable (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
variable (hCW : CW93PublishedFiniteStatement31 k R)
variable (hEP : (EPActualDirectNativeCoker31 k (Source.presentation A e)
  (Source.regular_fibre A nz) hCW).IsEquivalence)
local notation "s₀" => Source.presentation A e
local notation "a₀" => Source.regular_fibre A nz
local notation "epi" => actualSYLiteralCoker_isEquivalence_of_directEP31 k (s₀) (a₀) hCW hEP
local notation "S₀" => actualLiteralCanonicalSingularity31 k (s₀) (a₀) (epi)
set_option maxRecDepth 4300

variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}

def actualEPFixedLiteralRaw31 (original : Presentation (S₀) Z K)
    (cones : Z.ConeConvention) : Source.Raw A e Z K where
  singular := S₀
  original := original
  orlov := actualLiteralCanonicalOrlov31 k (s₀) (a₀) (epi)
  coker := actualLiteralCanonicalOrlov_entry31 k (s₀) (a₀) (epi)
  pv := actualLiteralCanonicalKoszul31 k (s₀) (a₀) (epi)
  cones := cones

theorem actualEPFixedLiteralRaw_supported31 (original : Presentation (S₀) Z K)
    (cones : Z.ConeConvention) :
    Nonempty (Route A.normalized.chart.geometry (Z.full (L.thickOf K)).world.enhancement) :=
  (actualEPFixedLiteralRaw31 A e nz hCW hEP original cones).supported nz

#print axioms actualEPFixedLiteralRaw31
#print axioms actualEPFixedLiteralRaw_supported31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
