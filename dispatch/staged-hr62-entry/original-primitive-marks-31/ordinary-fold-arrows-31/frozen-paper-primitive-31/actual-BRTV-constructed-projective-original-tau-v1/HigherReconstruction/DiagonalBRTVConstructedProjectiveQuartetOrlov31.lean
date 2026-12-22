import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetCokerRoute31
import HigherReconstruction.DiagonalBRTVActualSYFiniteQuartetOrlovApplication31

/-! The chosen projective pair is consumed by the already checked
original τ and its same Coker normalization. Entry, Coker and the
forward dg route are those of this very Orlov comparison. -/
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

local notation "τc" => actualConstructedProjectiveCokerSmallRoute31 s Q a hNamed hLift hK hCW d hcard hObj hOn

def actualConstructedProjectiveCokerNormalization31 :
    actualSYCokerDGRouteNormalization31 k s a (τc) :=
  actualSYFiniteQuartetNormalization31 s Q P₁c P₂c a H₁c H₂c hK hCW d hcard hObj hOn

def actualConstructedProjectiveOrlov31 :
    Orlov s (actualSYReferenceSingularity31 k (R:=R)) (ordinary F) :=
  actualSYFiniteQuartetOrlov31 s Q P₁c P₂c a H₁c H₂c hK hCW d hcard hObj hOn

theorem actualConstructedProjectiveOrlov_entry31 :
    (actualConstructedProjectiveOrlov31 s Q a hNamed hLift hK hCW d hcard hObj hOn).Entry :=
  actualSYFiniteQuartetOrlov_entry31 s Q P₁c P₂c a H₁c H₂c hK hCW d hcard hObj hOn

theorem actualConstructedProjectiveOrlov_coker31 :
    (actualConstructedProjectiveOrlov31 s Q a hNamed hLift hK hCW d hcard hObj hOn).Coker :=
  actualSYFiniteQuartetOrlov_coker31 s Q P₁c P₂c a H₁c H₂c hK hCW d hcard hObj hOn

theorem actualConstructedProjectiveOrlov_forward31 (b : Affine F) :
    (actualConstructedProjectiveOrlov31 s Q a hNamed hLift hK hCW d hcard hObj hOn).forward b =
      actualConstructedProjectiveSYSmallRoute31 s Q a hNamed hLift hK hCW d hcard hObj hOn :=
  rfl

include Q hNamed hLift hK hCW d hcard hObj hOn in
theorem actualConstructedProjectiveCokerIsEquivalence31 :
    (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence :=
  actualSYFiniteQuartetCokerIsEquivalence31 s Q P₁c P₂c a H₁c H₂c hK hCW d hcard hObj hOn

#print axioms actualConstructedProjectiveCokerNormalization31
#print axioms actualConstructedProjectiveOrlov31
#print axioms actualConstructedProjectiveOrlov_entry31
#print axioms actualConstructedProjectiveOrlov_coker31
#print axioms actualConstructedProjectiveOrlov_forward31
#print axioms actualConstructedProjectiveCokerIsEquivalence31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
