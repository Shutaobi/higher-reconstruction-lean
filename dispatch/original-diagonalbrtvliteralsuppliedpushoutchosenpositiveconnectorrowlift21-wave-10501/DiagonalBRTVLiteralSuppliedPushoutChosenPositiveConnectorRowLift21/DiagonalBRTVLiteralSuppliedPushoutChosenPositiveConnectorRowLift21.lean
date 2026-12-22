import HigherReconstruction.DiagonalBRTVLiteralSuppliedPushoutChosenPositiveConnector21
import HigherReconstruction.DiagonalBRTVLiteralFixedTopStableSuspensionBetaIso21

/-! The same supplied pushout's chosen connector is the actual
Frobenius representative from a map of the two suspension rows.
Compose the given lift into the literal row with the inverse lift
out of it. The middle and quotient arrows commute before passage
to stable classes. No triangulation is assumed or constructed here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory CategoryTheory.Limits FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 HigherReconstruction.FiniteQuotient.Recognition.Periodic
open _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable {R k I : Type} [CommRing R] [IsLocalRing R] [Field k] [Algebra k R] [Fintype I]
    {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F} {d : ℕ}
variable (J' : Coh R) (S' : CMObj R d)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.val.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
variable {U : ModuleCat R}
variable {iW : ModuleCat.of R (s.entryCok T.down).M ⟶ U} {bW : ModuleCat.of R J'.M ⟶ U}
variable (hW : IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i) iW bW)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalSuppliedPushoutChosenPositiveConnector_of_rowLift21
    (aAff : Affine F) (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d)
    (v_sup : J'.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
    (β_sup : S'.val.M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
    (h_sup_i : ∀ x, v_sup (top.i x) = literalShiftInclR31 s Q.down x)
    (h_sup_p : ∀ y, β_sup (top.p y) = literalSignedShiftQuotientR21 s Q.down (v_sup y)) :
    let A := literalEntryCokerStableCMObject21 k s aAff d hBase Q
    let S := literalEntryCokerStableCMObject21 k s aAff d hBase
      (ULift.up (Factor.literalSuspendFactor31 Q.down))
    let E := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase A
    let W := literalSuppliedPushoutCMObject21 s J' S' top g hW aAff hcard hBase
    letI := actualOrdinaryStableCMCategory31 R d
    let G := actualOrdinaryStableCMPositiveSuspensionFunctor31 s aAff hcard hBase
    ∀ (v_chosen : E.J.val.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
      (β_chosen : E.S.val.M →ₗ[R] S.val.M) (e_sup : S' ≅ S) (e_chosen : G.obj A ≅ S),
      (∀ x, v_chosen (E.row.i x) = literalShiftInclR31 s Q.down x) →
      (∀ y, β_chosen (E.row.p y) = literalSignedShiftQuotientR21 s Q.down (v_chosen y)) →
      e_sup.hom = actualOrdinaryStableCMClass31 R d (U:=S') (V:=S) β_sup →
      e_chosen.hom = actualOrdinaryStableCMClass31 R d (U:=E.S) (V:=S) β_chosen →
      ∃ (w : J'.M →ₗ[R] E.J.val.M) (γ : S'.val.M →ₗ[R] E.S.val.M),
        (∀ x, w (top.i x) = E.row.i x) ∧
        (∀ y, γ (top.p y) = E.row.p (w y)) ∧
        literalSuppliedPushoutChosenPositiveConnector21 s J' S' top g hW aAff hcard hBase
          e_sup e_chosen =
          actualOrdinaryStableCMClass31 R d (U:=W) (V:=E.S)
            (γ.comp (Slice.exactTop_suppliedPushoutDesc21 top g hW).hom) :=
  fun v_chosen β_chosen e_sup e_chosen h_chosen_i h_chosen_p he_sup he_chosen => by
    let A := literalEntryCokerStableCMObject21 k s aAff d hBase Q
    let S := literalEntryCokerStableCMObject21 k s aAff d hBase
      (ULift.up (Factor.literalSuspendFactor31 Q.down))
    let E := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase A
    let W := literalSuppliedPushoutCMObject21 s J' S' top g hW aAff hcard hBase
    letI := actualOrdinaryStableCMCategory31 R d
    letI : Module.Free R E.J.val.M := E.free
    letI : Module.Projective R E.J.val.M := inferInstance
    obtain ⟨u,α,e₀,hu,hα,he₀h,he₀i⟩ :=
      literalFixedTopStableSuspensionBetaIso21 s Q aAff E.J.val E.S E.row hBase
        v_chosen h_chosen_i β_chosen h_chosen_p
    have he₀ : e₀ = e_chosen := by
      apply Iso.ext
      exact he₀h.trans he_chosen.symm
    have h_inv : e_chosen.inv = actualOrdinaryStableCMClass31 R d (U:=S) (V:=E.S) α :=
      (congrArg (fun z : E.S ≅ S => z.inv) he₀).symm.trans he₀i
    let w : J'.M →ₗ[R] E.J.val.M := u.comp v_sup
    let γ : S'.val.M →ₗ[R] E.S.val.M := α.comp β_sup
    have hw (x : A.val.M) : w (top.i x) = E.row.i x :=
      (congrArg (fun y : (s.literalShiftFreeCoh31 Q.down).M => u y) (h_sup_i x)).trans (hu x)
    have hγ (y : J'.M) : γ (top.p y) = E.row.p (w y) :=
      (congrArg (fun z : S.val.M => α z) (h_sup_p y)).trans (hα (v_sup y))
    have hc : e_sup.hom ≫ e_chosen.inv =
        actualOrdinaryStableCMClass31 R d (U:=S') (V:=E.S) γ := calc
      _ = actualOrdinaryStableCMClass31 R d (U:=S') (V:=S) β_sup ≫
            actualOrdinaryStableCMClass31 R d (U:=S) (V:=E.S) α :=
        congrArg₂ (fun (a : S' ⟶ S) (b : S ⟶ E.S) => a ≫ b) he_sup h_inv
      _ = _ := actualOrdinaryStableCMClass_comp31 R d (U:=S') (V:=S) (W:=E.S) β_sup α
    refine ⟨w,γ,hw,hγ,?_⟩
    let p : W.val.M →ₗ[R] S'.val.M := (Slice.exactTop_suppliedPushoutDesc21 top g hW).hom
    change (actualOrdinaryStableCMClass31 R d (U:=W) (V:=S') p ≫ e_sup.hom) ≫ e_chosen.inv =
      actualOrdinaryStableCMClass31 R d (U:=W) (V:=E.S) (γ.comp p)
    rw [Category.assoc,hc]
    exact actualOrdinaryStableCMClass_comp31 R d (U:=W) (V:=S') (W:=E.S) p γ

#print axioms literalSuppliedPushoutChosenPositiveConnector_of_rowLift21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
