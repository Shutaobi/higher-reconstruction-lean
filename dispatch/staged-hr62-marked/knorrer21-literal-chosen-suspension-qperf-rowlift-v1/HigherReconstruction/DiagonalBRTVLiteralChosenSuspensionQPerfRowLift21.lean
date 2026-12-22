import HigherReconstruction.DiagonalBRTVLiteralSuppliedPushoutChosenPositiveConnectorRowLift21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfPositiveRight21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsTopConnectingNaturality21

/-! A literal map from the supplied top suspension row to the actual
chosen Frobenius row has the expected positive connecting square
under the canonical stalk localization. Use the same qAc roof and
the same sign isomorphism on the unchanged original source. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 HigherReconstruction.FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable {R k I : Type} [CommRing R] [IsLocalRing R] [Field k] [Algebra k R] [Fintype I]
    {F : P k I} (s : Fibre k R F) {Q : Z2.Label F} {d : ℕ}
variable (J' : Coh R) (S' : CMObj R d)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.val.M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalChosenSuspension_qPerfPositiveOfRowLift21 [Module.Projective R J'.M]
    (aAff : Affine F) (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) :
    let A := literalEntryCokerStableCMObject21 k s aAff d hBase Q
    let E := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase A
    letI : Module.Free R E.J.val.M := E.free
    letI : Module.Projective R E.J.val.M := inferInstance
    ∀ (w : J'.M →ₗ[R] E.J.val.M) (γ : S'.val.M →ₗ[R] E.S.val.M),
      (∀ x, w (top.i x) = E.row.i x) →
      (∀ y, γ (top.p y) = E.row.p (w y)) →
      (qAc R ⋙ qPerf31 R).map
        (show object S'.val ⟶ object E.S.val from SYStalk.StalkComplex.morphism (M:=S'.val) (N:=E.S.val) γ) ≫
      (literalFixedStableRowsPositiveSuspensionIso21 s (Q:=Q) E.J.val E.S.val E.row).hom =
      (literalFixedStableRowsPositiveSuspensionIso21 s (Q:=Q) J' S'.val top).hom :=
  fun w γ hi hp => by
    let A := literalEntryCokerStableCMObject21 k s aAff d hBase Q
    let E := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase A
    letI : Module.Free R E.J.val.M := E.free
    letI : Module.Projective R E.J.val.M := inferInstance
    let Lq : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
    let g : object S'.val ⟶ object E.S.val :=
      SYStalk.StalkComplex.morphism (M:=S'.val) (N:=E.S.val) γ
    let Y := nativeShift31 (object A.val) 1
    let δ : (qAc R).obj (object S'.val) ⟶ (qAc R).obj Y :=
      (literalFixedStableRowsTopConnectingQAc21 s (Q:=Q) J' S'.val top).1
    let δE : (qAc R).obj (object E.S.val) ⟶ (qAc R).obj Y :=
      (literalFixedStableRowsTopConnectingQAc21 s (Q:=Q) E.J.val E.S.val E.row).1
    let ν : Lq.obj Y ⟶ Lq.obj Y := Lq.map (literalStalkShiftOneNegIso21 A.val).hom
    have h : (qAc R).map g ≫ δE = δ :=
      literalFixedStableRowsTopConnecting_naturalQAc21 s (Q:=Q)
        J' E.J.val S'.val E.S.val top E.row w hi γ hp
    have h' : Lq.map g ≫ (qPerf31 R).map δE = (qPerf31 R).map δ :=
      ((qPerf31 R).map_comp ((qAc R).map g) δE).symm.trans
        (congrArg (fun f : (qAc R).obj (object S'.val) ⟶ (qAc R).obj Y => (qPerf31 R).map f) h)
    change Lq.map g ≫ ((qPerf31 R).map δE ≫ ν) = (qPerf31 R).map δ ≫ ν
    exact (Category.assoc (Lq.map g) ((qPerf31 R).map δE) ν).symm.trans
      (congrArg (fun f : Lq.obj (object S'.val) ⟶ Lq.obj Y => f ≫ ν) h')

#print axioms literalChosenSuspension_qPerfPositiveOfRowLift21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
