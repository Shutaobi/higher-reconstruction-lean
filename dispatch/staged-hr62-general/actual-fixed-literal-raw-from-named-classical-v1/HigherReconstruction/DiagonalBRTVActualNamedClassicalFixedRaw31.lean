import HigherReconstruction.DiagonalBRTVActualFixedLiteralRawCore31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSigmaEquivViaSameNativeClassicalOneWay31

/-! Feed the same native named ordinary classical comparison into
the fixed literal Raw model. Neither a different Σ nor an old
arbitrary projection enters this construction. -/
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

theorem actualNamedClassicalFixedCokerEquiv31 :
    (actualSYReferenceLiteralCokerFunctor31 k (I:=I) (R:=R) (F:=A.normalized.potential)
      (s₀) (a₀)).IsEquivalence :=
  actualSYReferenceSigmaIsEquivalence_of_sameNativeClassicalOneWay31 k
    (I:=I) (R:=R) (F:=A.normalized.potential) (s₀) (a₀) hCW hObj hMap

local notation "qΣ" => actualNamedClassicalFixedCokerEquiv31 A e nz hCW hObj hMap

def actualNamedClassicalFixedSourceModel31 : Singularity k R :=
  actualFixedLiteralSourceModel31 A e nz (qΣ)

variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}

def actualNamedClassicalFixedRaw31
    (original : Presentation (actualNamedClassicalFixedSourceModel31 A e nz hCW hObj hMap) Z K)
    (cones : Z.ConeConvention) : Source.Raw A e Z K :=
  actualFixedLiteralRaw31 A e nz (qΣ) original cones

#print axioms actualNamedClassicalFixedCokerEquiv31
#print axioms actualNamedClassicalFixedSourceModel31
#print axioms actualNamedClassicalFixedRaw31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
