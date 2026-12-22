import HigherReconstruction.DiagonalBRTVLiteralFixedTopReverseMiddleFromMCM21
import HigherReconstruction.DiagonalBRTVLiteralFixedTopReverseConnectingQPerf21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfBivariantDiagram21

/-! Supply the reverse middle lift and quotient comparison for the
given original MCM suspension quotient S', and read the resulting
connector on the actual supplied W and the actual standard cone of
the same ordinary map g. No geometric Dist is assumed or asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable {R k I : Type} [CommRing R] [Field k] [Algebra k R] [Fintype I] [IsLocalRing R]
    {F : P k I} (s : Fibre k R F) (Q : Z2.Label F) (aAff : Affine F)
variable {d : ℕ} (J' : Coh R) (S' : CMObj R d)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.val.M)
local notation "srcQ" => s.entryCok Q.down
local notation "J" => s.literalShiftFreeCoh31 Q.down
local notation "S" => s.entryCok (Factor.literalSuspendFactor31 Q.down)
local notation "Lq" => (qAc R ⋙ qPerf31 R)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalFixedTopReverseFromMCM_recoversPositiveSuspension21 [Module.Projective R J'.M]
    (hcard : Fintype.card I = d+1) :
    letI : Module.Projective R (J).M := literalShiftFreeCoh_projective21 s Q.down
    ∃ (v₀ : J'.M →ₗ[R] (J).M) (β : S'.val.M →ₗ[R] (S).M),
      (∀ x, v₀ (top.i x) = literalShiftInclR31 s Q.down x) ∧
      (∀ z, β (top.p z) = literalSignedShiftQuotientR21 s Q.down (v₀ z)) ∧
      (Lq).map (show object S'.val ⟶ object S from
        SYStalk.StalkComplex.morphism (M:=S'.val) (N:=S) β) =
        (literalFixedStableRowsPositiveSuspensionIso21 s (Q:=Q) J' S'.val top).hom ≫
          (literalSignedShiftRowPositiveSuspensionIso21 s Q aAff).inv := by
  letI : Module.Projective R (J).M := literalShiftFreeCoh_projective21 s Q.down
  obtain ⟨v₀,hv⟩ := literalFixedTopReverseMiddleLift_of_actualMCMQuotient21 s Q aAff hcard J' S' top
  obtain ⟨β,hβ,h⟩ := literalFixedTopReverseLift_recoversPositiveSuspension21 s Q aAff J' S'.val top v₀ hv
  exact ⟨v₀,β,hv,hβ,h⟩

variable {T : Z2.Label F} (W : Coh R) (bot : Slice R (s.entryCok T.down).M W.M S'.val.M)
variable (g : (srcQ).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)

theorem literalFixedRows_reverseMCMConnector_onSameStandardCone21 [Module.Projective R J'.M]
    (hcard : Fintype.card I = d+1) :
    letI : Module.Projective R (J).M := literalShiftFreeCoh_projective21 s Q.down
    let D := literalFixedStableRowsQPerfDiagram21 s (Q:=Q) (T:=T) J' W S'.val top bot g b' hl hr
    let p : object W ⟶ object S'.val := SYStalk.StalkComplex.morphism (M:=W) (N:=S'.val) bot.p
    let σ := literalSignedShiftRowPositiveSuspensionIso21 s Q aAff
    ∃ (v₀ : J'.M →ₗ[R] (J).M) (β : S'.val.M →ₗ[R] (S).M),
      (∀ x, v₀ (top.i x) = literalShiftInclR31 s Q.down x) ∧
      (∀ z, β (top.p z) = literalSignedShiftQuotientR21 s Q.down (v₀ z)) ∧
      D.1.1.hom ≫ (Lq).map p ≫
        (Lq).map (show object S'.val ⟶ object S from
          SYStalk.StalkComplex.morphism (M:=S'.val) (N:=S) β) ≫ σ.hom =
        (Lq).map (ordinaryStalkConePositiveSourceProjection21 (A:=srcQ) (B:=s.entryCok T.down) g) := by
  letI : Module.Projective R (J).M := literalShiftFreeCoh_projective21 s Q.down
  let D := literalFixedStableRowsQPerfDiagram21 s (Q:=Q) (T:=T) J' W S'.val top bot g b' hl hr
  let p : object W ⟶ object S'.val := SYStalk.StalkComplex.morphism (M:=W) (N:=S'.val) bot.p
  let σ := literalSignedShiftRowPositiveSuspensionIso21 s Q aAff
  obtain ⟨v₀,β,hv,hβ,_⟩ :=
    literalFixedTopReverseFromMCM_recoversPositiveSuspension21 s Q aAff J' S' top hcard
  let z : object S'.val ⟶ object S := SYStalk.StalkComplex.morphism (M:=S'.val) (N:=S) β
  have hs : (Lq).map z ≫ σ.hom = D.1.2.hom :=
    literalFixedTopReverseSignedQuotient_positiveQPerf21 s Q aAff J' S'.val top v₀ hv β hβ
  refine ⟨v₀,β,hv,hβ,?_⟩
  have h := congrArg (fun f : (Lq).obj (object S'.val) ⟶
      (Lq).obj (nativeShift31 (object srcQ) 1) => D.1.1.hom ≫ (Lq).map p ≫ f) hs
  exact h.trans D.2.2

#print axioms literalFixedTopReverseFromMCM_recoversPositiveSuspension21
#print axioms literalFixedRows_reverseMCMConnector_onSameStandardCone21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
