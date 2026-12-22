import HROriginalKMOriginalResidualOffXGlobal
import HROriginalKMOriginalResidualOffYGlobal
import HROriginalKMOriginalSecondGroupInverseAtlas
import HROriginalKMOffIdentityPasting

/-! Eight actual principal pieces for the second map: the full
sixth chart plus X′, Y′ and the five old residual other-factor
opens. The two global arrows are the original group projections. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondOffEight
open W4Universal UniversalResidual UniversalResidual.HROriginalResidualOffSection
open HROriginalFirstWire HROriginalFirstRefinement HROriginalSecondSixthGlue HROriginalSecondToFirst
open HROriginalSecondGroupCommon HROriginalSecondGroupInverseAtlas
open OriginalRatioAmbient.HROriginalSecondVAtlasGlue
open OriginalRatioAmbient.HROriginalResidualOffGlobal
open OriginalRatioAmbient.HROriginalResidualOffXGlobal OriginalRatioAmbient.HROriginalResidualOffYGlobal
open HROriginalKMPrincipalRingScheme HROriginalKMOffIdentityPasting
universe u
variable (K : Type u) [Field K]

abbrev ResidualOffLabel := Fin 5 ⊕ Bool
def oldResidualOffDen : ResidualOffLabel → OldVChart K
  | .inl r => offPivotOtherDen K r
  | .inr false => oldVX K
  | .inr true => oldVY K

abbrev oldResidualOffDomain (b : ResidualOffLabel) : Scheme.{u} :=
  Spec (CommRingCat.of (Localization.Away (oldResidualOffDen K b)))

def oldResidualOffOpen (b : ResidualOffLabel) :
    oldResidualOffDomain K b ⟶ Spec (CommRingCat.of (OldVChart K)) :=
  exactPrincipalSpec (oldResidualOffDen K b)

variable [CharZero K]

def oldResidualOffLift : (b : ResidualOffLabel) → oldResidualOffDomain K b ⟶ vOriginalGlued K
  | .inl r => originalResidualOffIntoVAtlas K r
  | .inr false => originalResidualOffXIntoAtlas K
  | .inr true => originalResidualOffYIntoAtlas K

theorem oldResidualOff_isPullback (b : ResidualOffLabel) :
    IsPullback (oldResidualOffLift K b) (𝟙 _) (vOriginalToOld K) (oldResidualOffOpen K b) := by
  cases b with
  | inl r => exact originalResidualOffGlobal_isPullback K r
  | inr e =>
    cases e
    · exact originalResidualOffXGlobal_isPullback K
    · exact originalResidualOffYGlobal_isPullback K

abbrev SecondOffLabel := Option ResidualOffLabel
abbrev originalSecondOffDomain : SecondOffLabel → Scheme.{u}
  | none => Spec (CommRingCat.of (OldUPrincipal K))
  | some b => oldResidualOffDomain K b

def originalOldVIntoFirst : Spec (CommRingCat.of (OldVChart K)) ⟶ firstWire K :=
  (oldVCutIso K).hom ≫ vIntoWire K

def originalSecondOffOpen : (b : SecondOffLabel) → originalSecondOffDomain K b ⟶ firstWire K
  | none => puIntoWire K
  | some b => oldResidualOffOpen K b ≫ originalOldVIntoFirst K

omit [CharZero K] in
theorem originalSecondOffOpen_isOpen (b : SecondOffLabel) : IsOpenImmersion (originalSecondOffOpen K b) := by
  cases b with
  | none => exact puIntoWire_open K
  | some j =>
    letI := exactPrincipalSpec_open (oldResidualOffDen K j)
    letI := vIntoWire_open K
    change IsOpenImmersion (exactPrincipalSpec (oldResidualOffDen K j) ≫ ((oldVCutIso K).hom ≫ vIntoWire K))
    infer_instance

def originalSecondOffLift : (b : SecondOffLabel) → originalSecondOffDomain K b ⟶ literalSixChartScheme K
  | none => literalSixChartIncl K none
  | some b => oldResidualOffLift K b ≫ newGroupIncl K false

theorem originalSecondOffPiece_isPullback (b : SecondOffLabel) :
    IsPullback (originalSecondOffLift K b) (𝟙 _) (literalSixChartToFirst K) (originalSecondOffOpen K b) := by
  cases b with
  | none => exact originalSecondOverPu_isPullback K
  | some j =>
    have h := identityPullback_postcomp_iso (oldResidualOff_isPullback K j) (oldVCutIso K)
    simpa only [originalSecondOffLift, originalSecondOffOpen, originalOldVIntoFirst, Category.assoc] using
      h.paste_horiz (originalSecondOverV_isPullback K)

#print axioms originalSecondOffOpen_isOpen
#print axioms originalSecondOffPiece_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondOffEight
