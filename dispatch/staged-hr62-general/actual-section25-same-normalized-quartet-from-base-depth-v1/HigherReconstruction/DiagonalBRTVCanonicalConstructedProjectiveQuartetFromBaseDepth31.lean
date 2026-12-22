import HigherReconstruction.DiagonalBRTVNativeMCMStalkCoverOfBaseDepth31
import HigherReconstruction.DiagonalBRTVCanonicalConstructedProjectiveQuartetFromNamed31
import HigherReconstruction.DiagonalBRTVNonzeroNormalizedEquationCardPred31

/-! The original normalized packet with the object-cover field proved
from base depth, on precisely the Fibre of the already verified
canonical constructor. That constructor supplies the same all-K
perfect localization and literal Coker fullness; neither is replaced. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open Fibre SYStalk.OmegaCup31
open FiniteQuotient.Recognition.Periodic
universe u v
variable {k I R : Type u} {J : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [IsLocalRing R] [Algebra k R]
variable (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)
attribute [local irreducible] Source.presentation
local notation "Fπ" => A.normalized.potential
local notation "Sπ" => Source.presentation A e

def canonicalConstructedProjectiveQuartetFromBaseDepth31 (nz : A.potential ≠ 0)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hBase : Depth.AtLeast R R (Fintype.card I - 1)) :
    ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I) (R:=R) (F:=Fπ) (Sπ) := by
  let a : Affine (Fπ) := Source.regular_fibre A nz
  have hObj : SecondDerivedMCMStalkCover31 R (Fintype.card I - 1) :=
    actualNativeSecondDerivedMCMStalkCover_of_baseDepth31 (Sπ) a (Fintype.card I - 1)
      (Source.normalizedEquationCardPred31 A nz) hBase
  exact canonicalConstructedProjectiveQuartetFromNamed31 A e nz hNamed hLift hCW hObj

#print axioms canonicalConstructedProjectiveQuartetFromBaseDepth31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
end
