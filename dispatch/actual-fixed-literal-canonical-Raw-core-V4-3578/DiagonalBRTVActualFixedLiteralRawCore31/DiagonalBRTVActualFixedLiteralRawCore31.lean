import HigherReconstruction.DiagonalBRTVActualFixedLiteralRawFields31

/-! Specialize the checked affine fields to the actual normalized
Source. Use ordinary typed functions for the fixed Coker model and
the fixed fibre; no notation captures A in a dependent binder. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
universe u v
variable {k I R : Type u} {J : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [IsLocalRing R] [Algebra k R]
variable (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
attribute [local irreducible] Source.presentation
set_option maxRecDepth 4300

abbrev actualFixedSourceCokerFunctor31 :=
  actualSYReferenceLiteralCokerFunctor31 k (I:=I) (R:=R) (F:=A.normalized.potential)
    (Source.presentation A e) (Source.regular_fibre A nz)

def actualFixedLiteralSourceModel31
    (hCokerEquiv : (actualFixedSourceCokerFunctor31 A e nz).IsEquivalence) : Singularity k R :=
  actualLiteralCanonicalSingularity31 k (I:=I) (R:=R) (F:=A.normalized.potential)
    (Source.presentation A e) (Source.regular_fibre A nz) hCokerEquiv

variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable (hCokerEquiv : (actualFixedSourceCokerFunctor31 A e nz).IsEquivalence)

def actualFixedLiteralRaw31
    (original : Presentation (actualFixedLiteralSourceModel31 A e nz hCokerEquiv) Z K)
    (cones : Z.ConeConvention) : Source.Raw A e Z K :=
  fixedLiteralMarkedFields_toOriginalRaw31 A e
    (fixedLiteralMarkedFields31 k (I:=I) (R:=R) (F:=A.normalized.potential)
      (Source.presentation A e) (Source.regular_fibre A nz) hCokerEquiv original cones)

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
