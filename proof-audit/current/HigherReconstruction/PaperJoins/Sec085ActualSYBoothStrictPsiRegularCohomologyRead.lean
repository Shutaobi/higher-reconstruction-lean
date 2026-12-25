import HigherReconstruction.PaperJoins.Sec085ActualSYBoothLiteralColumnCoefficients
import HigherReconstruction.PaperJoins.Sec085CanonicalOldGammaGradeIsLiteralStalk
import HigherReconstruction.KDCoefficient
import HigherReconstruction.DiagonalBRTVOriginalTableRawChainsHCompare31

/- Read the exact coefficient of any strict Q action whose ordinary coefficients are the actual native ones in the very same
singularity World and its module projection. The raw result is transported
through the actual canonical grading comparison, not a newly chosen map. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open PointRecovery.Morita HigherReconstruction.Periodic HigherReconstruction.FiniteQuotient
open HigherReconstruction.FiniteQuotient.Standard Characteristic.K.HExt.Polar
open BRTV BRTV.Fibre BRTV.SYStalk.OmegaCup31 BRTV.SYStalk.StalkBounded
open HHPrimitive.COS HHBarMap.DGSide DiagonalClasses
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
variable (k R M : Type) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module k M] [IsScalarTower k R M]
local notation "Col" => FreeComponent.Column R M
local instance : Module.Finite R Col := ExactImage.finiteColumn R M
local notation "SrcQ" => (actualSYBoothSourceData85 k R M)
local notation "SYtbl" => actualSYTable31 k (R:=R)
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
local notation "ColObj" => object (actualSYBoothColumnCoh85 R M)
local notation "Y" => actualOriginalSYChosenWorld85 k R
local notation "E" => actualSYBoothColumnEnd85 k R M
local notation "L" => actualSYBoothColumnLabel85 k R M
abbrev ActualSYStrictBoothPsiType85 :=
  StrictDG (k:=k) (full (SrcQ)).W (full (SrcQ)).d (E).W (E).d

theorem actualSYBoothStrictPsi_coefficientGradeRead85
    (Ψ : ActualSYStrictBoothPsiType85 k R M)
    (coeffExact : ∀ a : Module.End R (R×M),
      Ψ.alg ((SrcQ).i a) = nativeBoothActualRegularCoeff85 k R M a)
    (a : Module.End R (R×M)) :
    ((Y).B.cohom (L) (L) 0 ((Ψ).onH 0 (coefficient (SrcQ) a))).val =
      (actualNativeTestPeriodicGrade31 (SYtbl) (ColObj) (ColObj) 0
        ((S).coh.fromMap (M:=actualSYBoothColumnCoh85 R M)
          (N:=actualSYBoothColumnCoh85 R M) (ExactImage.regularAction a))).val := by
  let c : (SYtbl).ZMap (ColObj) (ColObj) 0 :=
    actualSYCoherentCycle31 k (ExactImage.regularAction a)
  have he : (Ψ).cycles 0 (coefficientCycle (SrcQ) a) =
      actualTableRawChainsCycleEquiv31 (SYtbl) (actualNativeTestRawDist31 (SYtbl)) (ColObj) (ColObj) 0 c := by
    apply Subtype.ext
    exact coeffExact a
  rw [coefficient,StrictDG.onH_mk,he]
  change (actualTablePeriodicDGGradeCompare31 (SYtbl) (actualNativeTestHGradedDist31 (SYtbl))
    (actualNativeTestRawDist31 (SYtbl)) (ColObj) (ColObj) 0 (((Y).B.chain.cls (ColObj) (ColObj) 0)
      (actualTableRawChainsCycleEquiv31 (SYtbl) (actualNativeTestRawDist31 (SYtbl)) (ColObj) (ColObj) 0 c))).val = _
  let cmp := actualTablePeriodicDGGradeCompare31 (SYtbl) (actualNativeTestHGradedDist31 (SYtbl))
    (actualNativeTestRawDist31 (SYtbl)) (ColObj) (ColObj) 0
  let raw := actualTableRawChains31 (SYtbl) (actualNativeTestRawDist31 (SYtbl))
  let u := actualTableRawChainsCycleEquiv31 (SYtbl) (actualNativeTestRawDist31 (SYtbl)) (ColObj) (ColObj) 0 c
  let cl := DiagonalClasses.cls ((SYtbl).hom (ColObj) (ColObj)) 0 c
  let z := actualTableRawChainsHCompare31 (SYtbl) (actualNativeTestRawDist31 (SYtbl))
    (ColObj) (ColObj) 0 cl
  have ez : raw.cls (ColObj) (ColObj) 0 u = z :=
    (actualTableRawChainsHCompare_cls31 (SYtbl) (actualNativeTestRawDist31 (SYtbl)) c).symm
  change (cmp (raw.cls (ColObj) (ColObj) 0 u)).val = _
  calc
    _ = (cmp z).val := congrArg (fun x => (cmp x).val) ez
    _ = (actualTablePeriodicHGradeEquiv31 (SYtbl) (actualNativeTestHGradedDist31 (SYtbl))
        (ColObj) (ColObj) 0 cl).val :=
      congrArg Subtype.val (actualTablePeriodicDGGradeCompare_onNative31 (SYtbl)
        (actualNativeTestHGradedDist31 (SYtbl)) (actualNativeTestRawDist31 (SYtbl))
        (ColObj) (ColObj) 0 cl)
    _ = _ := rfl

theorem actualSYBoothStrictPsi_chosenGammaCoefficient85
    (Ψ : ActualSYStrictBoothPsiType85 k R M)
    (coeffExact : ∀ a : Module.End R (R×M),
      Ψ.alg ((SrcQ).i a) = nativeBoothActualRegularCoeff85 k R M a)
    (a : Module.End R (R×M)) :
    ((Y).B.cohom (L) (L) 0 ((Ψ).onH 0 (coefficient (SrcQ) a))).val =
      actualChosenStalkGradedMap85 (Y) (actualOriginalSYStalkGamma85 k R)
        (actualOriginalSYChosenRead85 k R) (actualOriginalSYStalkReflexiveMark85 k R)
        (actualSYBoothColumnCoh85 R M) (actualSYBoothColumnCoh85 R M) (ExactImage.regularAction a) := by
  rw [actualOriginalSYChosenGradeIsLiteralStalk85 k R]
  exact actualSYBoothStrictPsi_coefficientGradeRead85 k R M Ψ coeffExact a

#print axioms actualSYBoothStrictPsi_coefficientGradeRead85
#print axioms actualSYBoothStrictPsi_chosenGammaCoefficient85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
