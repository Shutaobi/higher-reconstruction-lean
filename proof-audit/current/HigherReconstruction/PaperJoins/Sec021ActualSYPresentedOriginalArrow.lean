import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerLift31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian PointRecovery.Morita

universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

/-- Lift the given ordinary arrow between the two original modules through
their fixed presentations, and read that exact lift in the reference singularity. -/
theorem actualSYReference_presentedCokerArrow21 (a : Affine F) (Q T : Z2.Label F)
    (U V : Coh R) (eU : (s.entryCok Q.down).M ≃ₗ[R] U.M)
    (eV : (s.entryCok T.down).M ≃ₗ[R] V.M) (b : U.M →ₗ[R] V.M) :
    ∃ x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0,
      eV.toLinearMap.comp (s.onLiteralClosedCoker31 x) = b.comp eU.toLinearMap ∧
      (actualSYReferenceSingularity31 k (R:=R)).model.dg.comp (zero_add (0 : ℤ))
        ((actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=s.entryCok T.down) (N:=V) eV.toLinearMap)
        (actualSYReferenceLiteralCokerHom31 k s (Table.degreeZero x)) =
      (actualSYReferenceSingularity31 k (R:=R)).model.dg.comp (zero_add (0 : ℤ))
        ((actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=U) (N:=V) b)
        ((actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=s.entryCok Q.down) (N:=U) eU.toLinearMap) := by
  obtain ⟨x,hx⟩ : ∃ x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0,
      s.onLiteralClosedCoker31 x = eV.symm.toLinearMap.comp (b.comp eU.toLinearMap) := by
    apply s.originalLiteralCoker_lift31
    exact a.nonzerodivisor
  have he : eV.toLinearMap.comp (s.onLiteralClosedCoker31 x) = b.comp eU.toLinearMap := by
    rw [hx]
    exact LinearMap.ext (fun z => eV.apply_symm_apply (b (eU z)))
  refine ⟨x,he,?_⟩
  rw [actualSYReferenceLiteralCokerHom_cls31 k s a x]
  exact ((actualSYReferenceSingularity31 k (R:=R)).coh.mul (M:=s.entryCok Q.down) (N:=s.entryCok T.down) (T:=V)
    (s.onLiteralClosedCoker31 x) eV.toLinearMap).symm.trans <|
    (congrArg ((actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=s.entryCok Q.down) (N:=V)) he).trans <|
      (actualSYReferenceSingularity31 k (R:=R)).coh.mul (M:=s.entryCok Q.down) (N:=U) (T:=V) eU.toLinearMap b

#print axioms actualSYReference_presentedCokerArrow21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
