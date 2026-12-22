import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetPrintedMark31
import HigherReconstruction.DiagonalBRTVRaw

/-! Compose a *given* original dg identification carrying K to the exact
printed Fold with the constructed-projective literal Coker route. This
uses the checked mark on that specific τ and does not construct the
original enhancement's route or choose a replacement printed point. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient PointRecovery.Morita KoszulBounded31
open SYStalk.OmegaCup31
open MvPowerSeries DiagonalOrdinary DiagonalMixed DiagonalRight PointRecovery
open HigherReconstruction.Periodic (Cat)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s) (a : Affine F)
variable (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
variable (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
variable (hK : NativeAllKoszulPublishedVerdier31 s Q) (hCW : CW93PublishedFiniteStatement31 k R)
variable (d : ℕ) (hcard : Fintype.card I = d+1)
variable (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s)
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {b : I → P k I} (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

local notation "τc" =>
  actualConstructedProjectiveCokerSmallRoute31 s Q a hNamed hLift hK hCW d hcard hObj hOn

def actualConstructedProjectivePresentationFromPrinted31
    (ρ : Route Z.world.enhancement (ordinary F).model)
    (hρ : ρ.carries K (nativeAllKoszulPrintedPointLabel31 hb)) (hF : F ≠ 0) :
    Presentation (actualSYReferenceSingularity31 k (R:=R)) Z K where
  identify := ρ.trans (τc)
  residue :=
    ⟨nativeAllKoszulPrintedPointLabel31 hb, hρ,
      actualConstructedProjectivePrinted_carries31 s Q a hNamed hLift hK hCW d hcard hObj hOn h hb hF⟩

theorem actualConstructedProjectivePresentationFromPrinted_identify31
    (ρ : Route Z.world.enhancement (ordinary F).model)
    (hρ : ρ.carries K (nativeAllKoszulPrintedPointLabel31 hb)) (hF : F ≠ 0) :
    (actualConstructedProjectivePresentationFromPrinted31
      s Q a hNamed hLift hK hCW d hcard hObj hOn h hb ρ hρ hF).identify = ρ.trans (τc) :=
  rfl

#print axioms actualConstructedProjectivePresentationFromPrinted31
#print axioms actualConstructedProjectivePresentationFromPrinted_identify31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
