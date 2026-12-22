import HigherReconstruction.DiagonalBRTVLiteralSuppliedPushoutChosenPositiveConnector21
import HigherReconstruction.DiagonalBRTVLiteralDoubleSuspendCokerR21
import HigherReconstruction.DiagonalBRTVActualAmbientPresentationOfDepth31
import HigherReconstruction.DiagonalBRTVActualEntryCokOfAmbientPresentation31
import Mathlib.CategoryTheory.EssentialImage

/-! Essential surjectivity of the actual chosen positive suspension on
the existing ordinary stable MCM category. Present the given MCM
module by its ordinary literal Coker, then use that label's original
single suspension as a preimage. The chosen row and literal row are
compared by the signed quotient iso; the ordinary double-suspension
iso goes back to the original Coker, then to the given module. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 HigherReconstruction.FiniteQuotient.Recognition.Periodic
open _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable {R : Type} [CommRing R] [IsLocalRing R] {d : ℕ}
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private def actualOrdinaryStableCM_iso_of_linearEquiv31 {X Y : CMObj R d}
    (e : X.val.M ≃ₗ[R] Y.val.M) :
    letI := actualOrdinaryStableCMCategory31 R d
    X ≅ Y := by
  letI := actualOrdinaryStableCMCategory31 R d
  refine ⟨actualOrdinaryStableCMClass31 R d (U:=X) (V:=Y) e.toLinearMap,
    actualOrdinaryStableCMClass31 R d (U:=Y) (V:=X) e.symm.toLinearMap, ?_, ?_⟩
  · have h : e.symm.toLinearMap.comp e.toLinearMap =
        (LinearMap.id : X.val.M →ₗ[R] X.val.M) :=
      LinearMap.ext fun x => e.symm_apply_apply x
    exact (actualOrdinaryStableCMClass_comp31 R d (U:=X) (V:=Y) (W:=X)
      e.toLinearMap e.symm.toLinearMap).trans
      (congrArg (fun u : X.val.M →ₗ[R] X.val.M =>
        actualOrdinaryStableCMClass31 R d (U:=X) (V:=X) u) h)
  · have h : e.toLinearMap.comp e.symm.toLinearMap =
        (LinearMap.id : Y.val.M →ₗ[R] Y.val.M) :=
      LinearMap.ext fun y => e.apply_symm_apply y
    exact (actualOrdinaryStableCMClass_comp31 R d (U:=Y) (V:=X) (W:=Y)
      e.symm.toLinearMap e.toLinearMap).trans
      (congrArg (fun u : Y.val.M →ₗ[R] Y.val.M =>
        actualOrdinaryStableCMClass31 R d (U:=Y) (V:=Y) u) h)

variable {k I : Type} [Field k] [Fintype I] [Algebra k R] {F : P k I}
    (s : Fibre k R F)

theorem actualOrdinaryStableCMPositiveSuspension_hits31 (aAff : Affine F)
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) (A : CMObj R d) :
    letI := actualOrdinaryStableCMCategory31 R d
    let G := actualOrdinaryStableCMPositiveSuspensionFunctor31 s aAff hcard hBase
    ∃ X : CMObj R d, Nonempty (G.obj X ≅ A) := by
  letI := actualOrdinaryStableCMCategory31 R d
  obtain ⟨Pres⟩ : Nonempty (AmbientPresentationOfCoh31 s A.val) := by
    have hA : Subsingleton A.val.M ∨ Depth.AtLeast R A.val.M d := A.property
    rcases hA with h₀ | h₁
    · exact ambientPresentationOfZero31 s A.val h₀
    · exact ambientPresentationOfDepth31 s aAff d hcard A.val h₁
  obtain ⟨Q,⟨e⟩⟩ := actualEntryCokOfAmbientPresentation31 s A.val Pres
  let V : Z2.Label F := ULift.up (Factor.literalSuspendFactor31 Q.down)
  let X : CMObj R d := literalEntryCokerStableCMObject21 k s aAff d hBase V
  let Y : CMObj R d := literalEntryCokerStableCMObject21 k s aAff d hBase
    (ULift.up (Factor.literalSuspendFactor31 V.down))
  let G := actualOrdinaryStableCMPositiveSuspensionFunctor31 s aAff hcard hBase
  obtain ⟨_,_,e',_,_,_⟩ := literalChosenPositiveSuspensionBetaIso21 s aAff hcard hBase V
  have e₁ : G.obj X ≅ Y := e'
  let e₂ : Y.val.M ≃ₗ[R] A.val.M := (literalDoubleSuspendCokerR21 s Q.down).trans e
  exact ⟨X,⟨e₁ ≪≫ actualOrdinaryStableCM_iso_of_linearEquiv31 (X:=Y) (Y:=A) e₂⟩⟩

theorem actualOrdinaryStableCMPositiveSuspension_essSurj31 (aAff : Affine F)
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) :
    letI := actualOrdinaryStableCMCategory31 R d
    (actualOrdinaryStableCMPositiveSuspensionFunctor31 s aAff hcard hBase).EssSurj := by
  letI := actualOrdinaryStableCMCategory31 R d
  refine ⟨?_⟩
  intro A
  exact actualOrdinaryStableCMPositiveSuspension_hits31 s aAff hcard hBase A

#print axioms actualOrdinaryStableCMPositiveSuspension_hits31
#print axioms actualOrdinaryStableCMPositiveSuspension_essSurj31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
