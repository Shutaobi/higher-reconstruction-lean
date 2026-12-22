import HigherReconstruction.DiagonalBRTVActualFixedLiteralRawFields31

/-! Specialize the verified fixed literal bundle to the actual
normalized chart. Pin the coefficient, variable set and potential
before elaborating any named comparison proof. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
universe u v
variable {k I R : Type u} {J : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [IsLocalRing R] [Algebra k R]
variable (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
attribute [local irreducible] Source.presentation Source.regular_fibre
set_option maxRecDepth 4300

private abbrev actualFixedChartFibre31 : Fibre k R A.normalized.potential := Source.presentation A e
private abbrev actualFixedChartAffine31 : Affine A.normalized.potential := Source.regular_fibre A nz
local notation "s₀" => actualFixedChartFibre31 A e
local notation "a₀" => actualFixedChartAffine31 A nz

variable (hCokerEquiv : (actualSYReferenceLiteralCokerFunctor31 k (I:=I) (R:=R)
  (F:=A.normalized.potential) (s₀) (a₀)).IsEquivalence)

def actualFixedLiteralSourceModel31 : Singularity k R :=
  actualLiteralCanonicalSingularity31 k (I:=I) (R:=R) (F:=A.normalized.potential) (s₀) (a₀) hCokerEquiv

variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
def actualFixedLiteralRaw31
    (original : Presentation (actualFixedLiteralSourceModel31 A e nz hCokerEquiv) Z K)
    (cones : Z.ConeConvention) : Source.Raw A e Z K :=
  fixedLiteralMarkedFields_toOriginalRaw31 A e
    (fixedLiteralMarkedFields31 k (I:=I) (R:=R) (F:=A.normalized.potential)
      (s₀) (a₀) hCokerEquiv original cones)

theorem actualFixedLiteralRaw_supported31
    (original : Presentation (actualFixedLiteralSourceModel31 A e nz hCokerEquiv) Z K)
    (cones : Z.ConeConvention) :
    Nonempty (Route A.normalized.chart.geometry (Z.full (L.thickOf K)).world.enhancement) :=
  (actualFixedLiteralRaw31 A e nz hCokerEquiv original cones).supported nz

#print axioms actualFixedLiteralSourceModel31
#print axioms actualFixedLiteralRaw31
#print axioms actualFixedLiteralRaw_supported31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
