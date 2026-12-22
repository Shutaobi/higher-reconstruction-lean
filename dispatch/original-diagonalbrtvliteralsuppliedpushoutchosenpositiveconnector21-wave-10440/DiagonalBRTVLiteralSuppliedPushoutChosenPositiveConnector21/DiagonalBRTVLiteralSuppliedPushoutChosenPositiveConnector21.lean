import HigherReconstruction.DiagonalBRTVActualFrobeniusPositiveSuspensionFunctor31
import HigherReconstruction.DiagonalBRTVLiteralFixedTopStableSuspensionBetaIso21
import HigherReconstruction.DiagonalBRTVLiteralSuppliedPushoutCMStableArrows21

/-! The connector for the same supplied third point, with codomain the
actual positive suspension functor's chosen object. The supplied and
chosen row comparisons are kept separate; both land in literal Coker
of Sigma Q using the actual signed q_Q. No triangle is asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory CategoryTheory.Limits FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 HigherReconstruction.FiniteQuotient.Recognition.Periodic
open _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable {k I R : Type} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
    {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalChosenPositiveSuspensionBetaIso21 (aAff : Affine F) {d : ℕ}
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) (Q : Z2.Label F) :
    let A := literalEntryCokerStableCMObject21 k s aAff d hBase Q
    let S := literalEntryCokerStableCMObject21 k s aAff d hBase
      (ULift.up (Factor.literalSuspendFactor31 Q.down))
    let E := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase A
    letI := actualOrdinaryStableCMCategory31 R d
    let Splus := actualOrdinaryStableCMPositiveSuspensionFunctor31 s aAff hcard hBase
    ∃ (v₀ : E.J.val.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
      (β : E.S.val.M →ₗ[R] S.val.M) (e_chosen : Splus.obj A ≅ S),
      (∀ x, v₀ (E.row.i x) = literalShiftInclR31 s Q.down x) ∧
      (∀ y, β (E.row.p y) = literalSignedShiftQuotientR21 s Q.down (v₀ y)) ∧
      e_chosen.hom = actualOrdinaryStableCMClass31 R d (U:=E.S) (V:=S) β := by
  let A := literalEntryCokerStableCMObject21 k s aAff d hBase Q
  let E := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase A
  let L : ActualFrobeniusProjectiveRow31 A :=
    actualFrobeniusProjectiveRowOfCoker31 s aAff d hBase A Q
      (LinearEquiv.refl R (s.entryCok Q.down).M)
  have hL : L.row.i = literalShiftInclR31 s Q.down ∧
      L.row.p = literalSignedShiftQuotientR21 s Q.down :=
    actualFrobeniusProjectiveRow_originalArrows31 s aAff d hBase Q
  letI := actualOrdinaryStableCMCategory31 R d
  letI : Module.Free R E.J.val.M := E.free
  letI : Module.Projective R E.J.val.M := inferInstance
  obtain ⟨v₀,β,hv,hβ⟩ := actualFrobeniusChosenSuspension_liftExists31 E L LinearMap.id
  have hv' (x : A.val.M) : v₀ (E.row.i x) = literalShiftInclR31 s Q.down x :=
    (hv x).trans (LinearMap.congr_fun hL.1 x)
  have hβ' (y : E.J.val.M) :
      β (E.row.p y) = literalSignedShiftQuotientR21 s Q.down (v₀ y) :=
    (hβ y).trans (LinearMap.congr_fun hL.2 (v₀ y))
  obtain ⟨_,_,e,_,_,he,_⟩ := literalFixedTopStableSuspensionBetaIso21
    s Q aAff E.J.val E.S E.row hBase v₀ hv' β hβ'
  exact ⟨v₀,β,e,hv',hβ',he⟩

variable {Q T : Z2.Label F} {d : ℕ} (J' : Coh R) (S' : CMObj R d)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.val.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
variable {U : ModuleCat R}
variable {iW : ModuleCat.of R (s.entryCok T.down).M ⟶ U} {bW : ModuleCat.of R J'.M ⟶ U}
variable (hW : IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i) iW bW)

def literalSuppliedPushoutChosenPositiveConnector21 (aAff : Affine F)
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) :
    let A := literalEntryCokerStableCMObject21 k s aAff d hBase Q
    let S := literalEntryCokerStableCMObject21 k s aAff d hBase
      (ULift.up (Factor.literalSuspendFactor31 Q.down))
    let W := literalSuppliedPushoutCMObject21 s J' S' top g hW aAff hcard hBase
    letI := actualOrdinaryStableCMCategory31 R d
    let Splus := actualOrdinaryStableCMPositiveSuspensionFunctor31 s aAff hcard hBase
    (S' ≅ S) → (Splus.obj A ≅ S) → (W ⟶ Splus.obj A) :=
  fun e_sup e_chosen =>
    letI := actualOrdinaryStableCMCategory31 R d
    let pW := (literalSuppliedPushoutCMStableArrows21 s J' S' top g hW aAff hcard hBase).2.2
    (pW ≫ e_sup.hom) ≫ e_chosen.inv

theorem literalSuppliedPushoutChosenPositiveConnector_literalRead21 (aAff : Affine F)
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d)
    (β : S'.val.M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M) :
    let A := literalEntryCokerStableCMObject21 k s aAff d hBase Q
    let S := literalEntryCokerStableCMObject21 k s aAff d hBase
      (ULift.up (Factor.literalSuspendFactor31 Q.down))
    let W := literalSuppliedPushoutCMObject21 s J' S' top g hW aAff hcard hBase
    letI := actualOrdinaryStableCMCategory31 R d
    let Splus := actualOrdinaryStableCMPositiveSuspensionFunctor31 s aAff hcard hBase
    ∀ (e_sup : S' ≅ S) (e_chosen : Splus.obj A ≅ S),
      e_sup.hom = actualOrdinaryStableCMClass31 R d (U:=S') (V:=S) β →
      literalSuppliedPushoutChosenPositiveConnector21 s J' S' top g hW aAff hcard hBase
          e_sup e_chosen ≫ e_chosen.hom =
        actualOrdinaryStableCMClass31 R d (U:=W) (V:=S)
          (β.comp (Slice.exactTop_suppliedPushoutDesc21 top g hW).hom) :=
  fun e_sup e_chosen he => by
    let S := literalEntryCokerStableCMObject21 k s aAff d hBase
      (ULift.up (Factor.literalSuspendFactor31 Q.down))
    letI := actualOrdinaryStableCMCategory31 R d
    let pW := (literalSuppliedPushoutCMStableArrows21 s J' S' top g hW aAff hcard hBase).2.2
    change ((pW ≫ e_sup.hom) ≫ e_chosen.inv) ≫ e_chosen.hom = _
    rw [Category.assoc,e_chosen.inv_hom_id,Category.comp_id]
    exact (congrArg (fun z : S' ⟶ S => pW ≫ z) he).trans
      (literalSuppliedPushoutCMStableConnector_usesGivenBeta21 s J' S' top g hW aAff hcard hBase β)

#print axioms literalChosenPositiveSuspensionBetaIso21
#print axioms literalSuppliedPushoutChosenPositiveConnector21
#print axioms literalSuppliedPushoutChosenPositiveConnector_literalRead21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
