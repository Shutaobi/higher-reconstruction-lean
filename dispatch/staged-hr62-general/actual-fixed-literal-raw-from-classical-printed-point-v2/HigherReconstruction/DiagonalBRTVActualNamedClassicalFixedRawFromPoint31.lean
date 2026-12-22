import HigherReconstruction.DiagonalBRTVActualNamedClassicalFixedRaw31
import HigherReconstruction.DiagonalBRTVActualFixedLiteralPresentationFromPoint31

/-! When the given original dg route reaches the actual printed
matrix-factorization point, use its genuinely transported PV/coker
mark to supply the original Raw Presentation. This does not
construct the route or assume equality of arbitrary old models. -/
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
variable (hCW : CW93PublishedFiniteStatement31 k R)
variable (hObj : SecondDerivedPresentedStalkCover31 k (s₀))
variable (hMap : SecondDerivedEntryCokStableMapsOneWay31 k (s₀))
set_option maxRecDepth 4300

local notation "S₀" => actualNamedClassicalFixedSourceModel31 A e nz hCW hObj hMap
local notation "qΣ" => actualNamedClassicalFixedCokerEquiv31 A e nz hCW hObj hMap
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}

def actualNamedClassicalFixedRawFromPrintedPoint31
    (h : A.normalized.potential ∈ IsLocalRing.maximalIdeal (P k I)^2)
    {b : I → P k I} (hb : DiagonalMixed.Splits A.normalized.potential b)
    (ρ : Route Z.world.enhancement (S₀).model)
    (hρ : ρ.carries K (actualFixedLiteralPrintedPoint31 k hb))
    (cones : Z.ConeConvention) : Source.Raw A e Z K :=
  actualNamedClassicalFixedRaw31 A e nz hCW hObj hMap
    (actualFixedLiteralPresentationFromPoint31 k (I:=I) (R:=R) (F:=A.normalized.potential)
      (s₀) (a₀) (qΣ) (A.preserves_nonzero nz) h hb ρ hρ) cones

#print axioms actualNamedClassicalFixedRawFromPrintedPoint31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
