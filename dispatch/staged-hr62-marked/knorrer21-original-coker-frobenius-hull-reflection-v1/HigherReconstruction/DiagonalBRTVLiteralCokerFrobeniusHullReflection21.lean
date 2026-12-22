import HigherReconstruction.DiagonalBRTVLiteralCokerFrobeniusForward21
import HigherReconstruction.DiagonalBRTVLiteralCokerSaturationStableRetract21
import HigherReconstruction.DiagonalBRTVLiteralCokerSaturationFreeQuotient21

/-! The original standard cone-closure is exactly the original
module-predicate Frobenius hull on the same two Cokers. The reverse
uses the actual three rules of Coker saturation. At the last label
we retain the exact Coker isomorphism and lift its actual retraction,
rather than choosing a different label or assuming thick reflection.
No Takahashi theorem or geometric Dist is an input to this lemma. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita SYStalk.OmegaCup31
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
    [IsLocalRing R] {F : P k I} (s : Fibre k R F)

theorem literalStandardConeClosure_iff_actualCohFrobeniusForward21
    (aAff : Affine F) (d : ℕ) (hcard : Fintype.card I = d+1)
    (hBase : Depth.AtLeast R R d) (U V : Z2.Label F) :
    literalStandardConeClosure21 k U V ↔
      actualCohFrobeniusForwardHull21 d (s.entryCok U.down) (s.entryCok V.down) := by
  constructor
  · exact literalStandardConeClosure_toActualCohFrobeniusForward21 s aAff d hBase
  · intro hull pred hsplit hcone hU
    let Sat : Coh R → Prop := literalCokerOrdinaryIsoSaturation21 s pred
    have hClosed : ActualCohFrobeniusForwardClosed21 d Sat := by
      constructor
      · intro A B hA _ r hB
        exact literalCokerOrdinaryIsoSaturation_retract21 s aAff d hcard pred hsplit hA r hB
      · intro A J B j q _ hB hFree r hA
        let row : Slice R A.M J.M B.M := ⟨j,q,r.1,r.2.1,r.2.2⟩
        exact literalCokerOrdinaryIsoSaturation_freeQuotient21 s aAff d hcard pred hsplit row hFree hB hA
      · intro A W B i p _ _ _ r hA hB
        let row : Slice R A.M W.M B.M := ⟨i,p,r.1,r.2.1,r.2.2⟩
        exact literalCokerOrdinaryIsoSaturation_extension21 s aAff pred hsplit hcone row hA hB
    have hInitial : Sat (s.entryCok U.down) :=
      ⟨U,hU,⟨LinearEquiv.refl R (s.entryCok U.down).M⟩⟩
    obtain ⟨T,hT,⟨e⟩⟩ := hull Sat hClosed hInitial
    let C := s.entryCok V.down
    let K := s.literalShiftFreeCoh31 V.down
    have hp : Module.Projective R K.M := literalShiftFreeCoh_projective21 s V.down
    have hVT : literalOriginalCokerStableRetract21 C (s.entryCok T.down) := by
      refine ⟨e.symm.toLinearMap,e.toLinearMap,K,hp,0,0,?_⟩
      apply LinearMap.ext
      intro x
      change e (e.symm x) - x = (0 : C.M)
      exact (congrArg (fun y : C.M => y - x) (e.apply_symm_apply x)).trans (sub_self x)
    exact hsplit
      ((s.literalGrSplit_zero_iff_actualCokerRetract21 (Q:=V) (T:=T) aAff.nonzerodivisor).mpr hVT) hT

#print axioms literalStandardConeClosure_iff_actualCohFrobeniusForward21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
