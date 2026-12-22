import HigherReconstruction.DiagonalBRTVLiteralStableHeadCanonicalQPerfDiagram21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualThetaConnectingPositiveSmall21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftRowPositiveThetaNatural21

/-! Use the original literal Z row with the checked +i_Z d middle-leg
 correction. This keeps the actual ordinary head g and its native
 Test connector, with the same positive marker on A[1]. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F} (aAff : Affine F)
local notation "φ₀" => (algebraMap k (P k I))
local notation "HeadCoh" => s.entryCok Q.down
local notation "TargetCoh" => s.entryCok T.down
local notation "FreeCoh" => s.literalShiftFreeCoh31 Q.down
local notation "QuotCoh" => s.entryCok (Factor.literalSuspendFactor31 Q.down)
local notation "A₀" => object HeadCoh
local notation "B₀" => object TargetCoh
local notation "A₁" => nativeShift31 A₀ 1
local notation "Lq" => (qAc R ⋙ qPerf31 R)
local notation "Fr" => actualSYReferenceSecondFunctor31 k (R:=R)
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

def literalStableHeadCanonicalActualThetaThirdIso21
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) (g : (HeadCoh).M →ₗ[R] (TargetCoh).M)
    (d : (FreeCoh).M →ₗ[R] (TargetCoh).M)
    (hd : g - s.onLiteralClosedCoker31 a = d.comp (literalShiftInclR31 s Q.down)) :
    let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
    let C := ordinaryStalkCone31 (M:=HeadCoh) (N:=TargetCoh) g
    (Th).obj C ≅ (Th).obj (object Z) := by
  let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
  let C := ordinaryStalkCone31 (M:=HeadCoh) (N:=TargetCoh) g
  let η : Lq ⋙ Fr ≅ Th := eqToIso (actualSYReferenceSecondFunctor_nativeFac31 k (R:=R))
  let h := literalStableHeadCanonicalQPerfDiagram21 s a aAff g d hd
  exact ((η.app C).symm ≪≫ (Fr).mapIso h.1.1) ≪≫ η.app (object Z)

variable [IsLocalRing R] (hCW : CW93PublishedFiniteStatement31 k R)
local notation "SY" => actualSYTable31 k (R:=R)

theorem literalStableHeadCanonical_nativePositiveConnector21
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) (g : (HeadCoh).M →ₗ[R] (TargetCoh).M)
    (d : (FreeCoh).M →ₗ[R] (TargetCoh).M)
    (hd : g - s.onLiteralClosedCoker31 a = d.comp (literalShiftInclR31 s Q.down)) :
    let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
    let C := ordinaryStalkCone31 (M:=HeadCoh) (N:=TargetCoh) g
    let f : A₀ ⟶ B₀ := SYStalk.StalkComplex.morphism (M:=HeadCoh) (N:=TargetCoh) g
    let pz : object Z ⟶ object QuotCoh := SYStalk.StalkComplex.morphism (M:=Z) (N:=QuotCoh)
      (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a))
    let ρ : (SY).Hom C (object Z) 0 := (literalStableHeadCanonicalActualThetaThirdIso21 s aAff a g d hd).hom
    let bZ : (SY).Hom (object Z) A₁ 0 :=
      (Th).map pz ≫ (literalSignedShiftRowPositiveThetaSuspensionIso21 s Q aAff).hom
    let u : (SY).Hom A₁ A₀ 1 := actualCWFixedPositiveShiftMarkerSmall21 k s hCW A₀
    (SY).comp (add_zero (1:ℤ)) ((SY).comp (add_zero (1:ℤ)) u bZ) ρ =
      actualCWSmallFixedConeConnectingClass21 k s hCW f := by
  let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
  let top : Slice R (HeadCoh).M (FreeCoh).M (QuotCoh).M := literalSignedShiftSlice21 s Q aAff
  let bot : Slice R (TargetCoh).M Z.M (QuotCoh).M := literalNativeClosedCokerBottomSlice21 s a aAff.nonzerodivisor
  let b := literalStableHeadCanonicalFreeLeg21 s a d
  let h := literalStableHeadCanonicalAdjustedRows21 s a aAff.nonzerodivisor g d hd
  letI : Module.Projective R (FreeCoh).M := literalShiftFreeCoh_projective21 s Q.down
  exact literalFixedStableRows_actualThetaConnectingPositiveSmall21 k s hCW (Q:=Q) (T:=T)
    FreeCoh Z QuotCoh top bot g b h.1 h.2

#print axioms literalStableHeadCanonicalActualThetaThirdIso21
#print axioms literalStableHeadCanonical_nativePositiveConnector21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
