import HigherReconstruction.DiagonalBRTVLiteralFixedBottomCokerMiddleMCMDepth21
import HigherReconstruction.DiagonalBRTVLiteralNativeAndSuppliedCokerRows21
import HigherReconstruction.DiagonalBRTVLiteralStandardTakahashiSameCoker21
import HigherReconstruction.DiagonalBRTVActualOrdinaryStableCMCategory31
import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded

/-! Put the original supplied ordinary pushout itself in the actual
stable-CM category. The head, inclusion and pushout desc are ordinary
classes on these labels. The positive connector keeps any actual
quotient comparison beta already selected on the same top row. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory CategoryTheory.Limits FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 HigherReconstruction.FiniteQuotient.Recognition.Periodic
open SYStalk.StalkBounded
open _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable {R k I : Type} [CommRing R] [IsLocalRing R] [Field k] [Algebra k R] [Fintype I]
    {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
variable {d : ℕ} (J' : Coh R) (S' : CMObj R d)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.val.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
variable {U : ModuleCat R}
variable {iW : ModuleCat.of R (s.entryCok T.down).M ⟶ U} {bW : ModuleCat.of R J'.M ⟶ U}
variable (hW : IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i) iW bW)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalSuppliedPushoutCMObject21 (aAff : Affine F)
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) : CMObj R d :=
  ⟨literalSuppliedThirdCokerCoh21 s J' S'.val top g hW,
    literalFixedBottomCokerMiddle_hasMCMDepth21 s aAff hcard hBase T
      (literalSuppliedThirdCokerCoh21 s J' S'.val top g hW) S'
      (literalSuppliedCokerBottomSlice21 s J' S'.val top g hW)⟩

theorem literalSuppliedPushoutCMObject_stalk21 (aAff : Affine F)
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) :
    object (literalSuppliedPushoutCMObject21 s J' S' top g hW aAff hcard hBase).val =
      object (literalSuppliedThirdCokerCoh21 s J' S'.val top g hW) := rfl

def literalSuppliedPushoutCMStableArrows21 (aAff : Affine F)
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) :
    let A := literalEntryCokerStableCMObject21 k s aAff d hBase Q
    let B := literalEntryCokerStableCMObject21 k s aAff d hBase T
    let C := literalSuppliedPushoutCMObject21 s J' S' top g hW aAff hcard hBase
    letI := actualOrdinaryStableCMCategory31 R d
    (A ⟶ B) × (B ⟶ C) × (C ⟶ S') := by
  let A := literalEntryCokerStableCMObject21 k s aAff d hBase Q
  let B := literalEntryCokerStableCMObject21 k s aAff d hBase T
  let C := literalSuppliedPushoutCMObject21 s J' S' top g hW aAff hcard hBase
  letI := actualOrdinaryStableCMCategory31 R d
  let p : C.val.M →ₗ[R] S'.val.M := (Slice.exactTop_suppliedPushoutDesc21 top g hW).hom
  exact ⟨actualOrdinaryStableCMClass31 R d (U:=A) (V:=B) g,
    actualOrdinaryStableCMClass31 R d (U:=B) (V:=C) iW.hom,
    actualOrdinaryStableCMClass31 R d (U:=C) (V:=S') p⟩

theorem literalSuppliedPushoutCMStableConnector_usesGivenBeta21 (aAff : Affine F)
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d)
    (β : S'.val.M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M) :
    let C := literalSuppliedPushoutCMObject21 s J' S' top g hW aAff hcard hBase
    let S := literalEntryCokerStableCMObject21 k s aAff d hBase
      (ULift.up (Factor.literalSuspendFactor31 Q.down))
    letI := actualOrdinaryStableCMCategory31 R d
    let u := literalSuppliedPushoutCMStableArrows21 s J' S' top g hW aAff hcard hBase
    u.2.2 ≫ actualOrdinaryStableCMClass31 R d (U:=S') (V:=S) β =
      actualOrdinaryStableCMClass31 R d (U:=C) (V:=S)
        (β.comp (Slice.exactTop_suppliedPushoutDesc21 top g hW).hom) := by
  let C := literalSuppliedPushoutCMObject21 s J' S' top g hW aAff hcard hBase
  let S := literalEntryCokerStableCMObject21 k s aAff d hBase
    (ULift.up (Factor.literalSuspendFactor31 Q.down))
  let p : C.val.M →ₗ[R] S'.val.M := (Slice.exactTop_suppliedPushoutDesc21 top g hW).hom
  exact actualOrdinaryStableCMClass_comp31 R d (U:=C) (V:=S') (W:=S) p β

#print axioms literalSuppliedPushoutCMObject21
#print axioms literalSuppliedPushoutCMObject_stalk21
#print axioms literalSuppliedPushoutCMStableArrows21
#print axioms literalSuppliedPushoutCMStableConnector_usesGivenBeta21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
