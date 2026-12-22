import HigherReconstruction.DiagonalBRTVLiteralChosenSuspensionQPerfRowLift21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfBivariantDiagram21

/-! On the actual supplied W, canonical stalk localization compares
the marked diagram to the standard cone of the same g. Its right
map is the very representative gamma p_W of the chosen connector
from 10501. Both squares are genuine maps; no Dist is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory CategoryTheory.Limits FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 HigherReconstruction.FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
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

private def literalSuppliedPushout_ordinaryQPerfDiagram21 [Module.Projective R J'.M] :=
  let W := literalSuppliedThirdCokerCoh21 s J' S'.val top g hW
  let bot := literalSuppliedCokerBottomSlice21 s J' S'.val top g hW
  let h := literalSuppliedCokerBottomSlice_reads21 s J' S'.val top g hW
  literalFixedStableRowsQPerfDiagram21 s (Q:=Q) (T:=T) J' W S'.val top bot g bW.hom h.2.2.1 h.2.2.2

theorem literalSuppliedPushoutChosenConnector_qPerfOnSameCone21 [Module.Projective R J'.M]
    (aAff : Affine F) (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d) :
    let A := literalEntryCokerStableCMObject21 k s aAff d hBase Q
    let B := literalEntryCokerStableCMObject21 k s aAff d hBase T
    let E := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase A
    let W := literalSuppliedPushoutCMObject21 s J' S' top g hW aAff hcard hBase
    let p : W.val.M →ₗ[R] S'.val.M := (Slice.exactTop_suppliedPushoutDesc21 top g hW).hom
    letI : Module.Free R E.J.val.M := E.free
    letI : Module.Projective R E.J.val.M := inferInstance
    let Lq := qAc R ⋙ qPerf31 R
    let D := literalSuppliedPushout_ordinaryQPerfDiagram21 s J' S' top g hW
    let σE := literalFixedStableRowsPositiveSuspensionIso21 s (Q:=Q) E.J.val E.S.val E.row
    ∀ (w : J'.M →ₗ[R] E.J.val.M) (γ : S'.val.M →ₗ[R] E.S.val.M),
      (∀ x, w (top.i x) = E.row.i x) →
      (∀ y, γ (top.p y) = E.row.p (w y)) →
      (Lq.map (literalOrdinaryStalkConeTargetInclusion21 (A:=A.val) (B:=B.val) g) ≫ D.1.1.hom =
        Lq.map (show object B.val ⟶ object W.val from
          SYStalk.StalkComplex.morphism (M:=B.val) (N:=W.val) iW.hom)) ∧
      (D.1.1.hom ≫ Lq.map (show object W.val ⟶ object E.S.val from
        SYStalk.StalkComplex.morphism (M:=W.val) (N:=E.S.val) (γ.comp p)) ≫ σE.hom =
        Lq.map (ordinaryStalkConePositiveSourceProjection21 (A:=A.val) (B:=B.val) g)) :=
  fun w γ hi hp => by
    let A := literalEntryCokerStableCMObject21 k s aAff d hBase Q
    let B := literalEntryCokerStableCMObject21 k s aAff d hBase T
    let E := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase A
    let W := literalSuppliedPushoutCMObject21 s J' S' top g hW aAff hcard hBase
    let p : W.val.M →ₗ[R] S'.val.M := (Slice.exactTop_suppliedPushoutDesc21 top g hW).hom
    letI : Module.Free R E.J.val.M := E.free
    letI : Module.Projective R E.J.val.M := inferInstance
    let Lq := qAc R ⋙ qPerf31 R
    let D := literalSuppliedPushout_ordinaryQPerfDiagram21 s J' S' top g hW
    let σE := literalFixedStableRowsPositiveSuspensionIso21 s (Q:=Q) E.J.val E.S.val E.row
    let σ := literalFixedStableRowsPositiveSuspensionIso21 s (Q:=Q) J' S'.val top
    let p₀ : object W.val ⟶ object S'.val := SYStalk.StalkComplex.morphism (M:=W.val) (N:=S'.val) p
    let γ₀ : object S'.val ⟶ object E.S.val := SYStalk.StalkComplex.morphism (M:=S'.val) (N:=E.S.val) γ
    let z : object W.val ⟶ object E.S.val := SYStalk.StalkComplex.morphism (M:=W.val) (N:=E.S.val) (γ.comp p)
    let pr := ordinaryStalkConePositiveSourceProjection21 (A:=A.val) (B:=B.val) g
    refine ⟨D.2.1,?_⟩
    have hσ : Lq.map γ₀ ≫ σE.hom = σ.hom :=
      literalChosenSuspension_qPerfPositiveOfRowLift21 s (Q:=Q) J' S' top aAff hcard hBase w γ hi hp
    let cW : OriginalCohCat31 R := ⟨W.val⟩
    let cS : OriginalCohCat31 R := ⟨S'.val⟩
    let cE : OriginalCohCat31 R := ⟨E.S.val⟩
    let f : cW ⟶ cS := p
    let kγ : cS ⟶ cE := γ
    have hz : z = p₀ ≫ γ₀ := (OriginalCohCat31.stalkFunctor31 R).map_comp f kγ
    have hpγ : Lq.map z = Lq.map p₀ ≫ Lq.map γ₀ :=
      (congrArg (fun f : object W.val ⟶ object E.S.val => Lq.map f) hz).trans (Lq.map_comp p₀ γ₀)
    have hD : D.1.1.hom ≫ Lq.map p₀ ≫ σ.hom = Lq.map pr := D.2.2
    change D.1.1.hom ≫ Lq.map z ≫ σE.hom = Lq.map pr
    calc
      _ = D.1.1.hom ≫ (Lq.map p₀ ≫ Lq.map γ₀) ≫ σE.hom :=
        congrArg (fun z => D.1.1.hom ≫ z ≫ σE.hom) hpγ
      _ = D.1.1.hom ≫ Lq.map p₀ ≫ (Lq.map γ₀ ≫ σE.hom) :=
        congrArg (fun z => D.1.1.hom ≫ z) (Category.assoc (Lq.map p₀) (Lq.map γ₀) σE.hom)
      _ = D.1.1.hom ≫ Lq.map p₀ ≫ σ.hom :=
        congrArg (fun z => D.1.1.hom ≫ Lq.map p₀ ≫ z) hσ
      _ = _ := hD

#print axioms literalSuppliedPushoutChosenConnector_qPerfOnSameCone21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
