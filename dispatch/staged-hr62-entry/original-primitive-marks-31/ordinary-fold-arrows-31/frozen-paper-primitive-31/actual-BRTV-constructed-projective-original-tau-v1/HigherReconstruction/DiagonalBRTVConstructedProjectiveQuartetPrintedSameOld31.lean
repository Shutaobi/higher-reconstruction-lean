import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetPrintedMark31
import HigherReconstruction.DiagonalBRTVActualQuartetSmallPrintedSameOld31

/-! The printed arrow of the constructed projective pair is the original
5463 low-to-raised-to-old read at that exact Fold label. This is a
comparison of the selected arrow, not only of the residue object. -/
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

variable {b : I → P k I}
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

theorem actualConstructedProjectivePrintedHomUp_sameOld31 (hF : F ≠ 0) :
    (liftOriginalHZeroFunctor31 (actualSYReferenceSingularity31 k (R:=R)).model.dg).map
      (actualConstructedProjectivePrintedEtaIso31 s Q a hNamed hLift hK hCW d hcard hObj hOn h hb hF).hom =
    ((actualQuartetSmallVsRaisedCokerHZero31 s Q P₁c P₂c a H₁c H₂c hK hCW d hcard hObj hOn).app
        (actualQuartetPrintedLiteralHZeroLabel31 hb) ≪≫
      (actualQuartetPrintedRaisedCompare31 s Q P₁c P₂c a H₁c H₂c hK hCW d hcard hObj hOn).app
        (actualQuartetPrintedLiteralHZeroLabel31 hb) ≪≫
      actualCommonQuartetPrintedEtaIso31 s Q P₁c P₂c a H₁c H₂c hK hCW d hcard hObj hOn h hb hF).hom :=
  actualQuartetSmallPrintedHomUp_sameOld31 s Q P₁c P₂c a H₁c H₂c hK hCW d hcard hObj hOn h hb hF

#print axioms actualConstructedProjectivePrintedHomUp_sameOld31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
