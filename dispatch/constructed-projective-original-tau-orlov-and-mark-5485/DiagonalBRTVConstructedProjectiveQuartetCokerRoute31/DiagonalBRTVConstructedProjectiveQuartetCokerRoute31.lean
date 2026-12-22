import HigherReconstruction.DiagonalBRTVActualKoszulCohsConstructedDoubleLiteralDrinfeld31
import HigherReconstruction.DiagonalBRTVNativeProjectiveQAcHomOntoStacks0649_31
import HigherReconstruction.DiagonalBRTVActualSYLiteralSmallRouteViaFiniteQuartet31

/-! Specialize the same original-universe route to the internally
constructed projective Q₁/Q₂. The two ordinary laws are the checked
applications of one exact named Drinfeld schema; only the exact Stacks
chain-lift statement is used for its projective Hom cut. The separate
all-K Q and hK still refer to the exact all-bounded quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient PointRecovery.Morita KoszulBounded31
open SYStalk.OmegaCup31
open MvPowerSeries DiagonalOrdinary DiagonalMixed DiagonalRight PointRecovery
open TableHomLift31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s) (a : Affine F)
variable (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
variable (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
variable (hK : NativeAllKoszulPublishedVerdier31 s Q) (hCW : CW93PublishedFiniteStatement31 k R)
variable (d : ℕ) (hcard : Fintype.card I = d+1)
variable (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s)

local notation "P₁c" => actualKoszulCohsConstructedFirstLiteral31 F
local notation "P₂c" => actualKoszulCohsConstructedDoubleLiteral31 s
local notation "H₁c" => actualKoszulCohsConstructedFirstLiteral_isLocalization31 F hNamed
local notation "H₂c" => actualKoszulCohsConstructedDoubleLiteral_isLocalization31 s a hNamed
  (nativeBoundedProjectiveQAcHomOnto_of_Stacks0649_31 hLift)

def actualConstructedProjectiveCokerSmallRoute31 :
    Route (ordinary F).model (actualSYReferenceSingularity31 k (R:=R)).model :=
  actualSYCokerSmallRouteViaFiniteQuartet31 s Q P₁c P₂c a H₁c H₂c hK hCW d hcard hObj hOn

def actualConstructedProjectiveSYSmallRoute31 :
    Route (actualSYReferenceSingularity31 k (R:=R)).model (ordinary F).model :=
  (actualConstructedProjectiveCokerSmallRoute31 s Q a hNamed hLift hK hCW d hcard hObj hOn).symm

#print axioms actualConstructedProjectiveCokerSmallRoute31
#print axioms actualConstructedProjectiveSYSmallRoute31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
