import HigherReconstruction.PaperJoins.Sec051NativeFrameRelations
import HigherReconstruction.DiagonalBRTVActualSYReferenceSigmaStalkOfAmbientPresentation31
import HigherReconstruction.DiagonalBRTVSecondDerivedMCMStalkCoverInternalAB31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerLift31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC

variable {k I R : Type} [Field k] [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] {F : P k I} (s : Fibre k R F)

set_option maxHeartbeats 700000
set_option maxRecDepth 5000

/-- Postcomposition by the very presentation isomorphism, on the existing
finite-free stable-Hom quotient, for an arbitrary original label Z. -/
private def presentedPostStable21 (Z Q : Z2.Label F) (C : Coh R)
    (e : (s.entryCok Q.down).M ≃ₗ[R] C.M) :
    StableHom R (s.entryCok Z.down).M (s.entryCok Q.down).M ≃ₗ[R]
      StableHom R (s.entryCok Z.down).M C.M := by
  apply nativeQuotientEquiv (postEquiv R (s.entryCok Z.down).M e)
    (nulls R (s.entryCok Z.down).M (s.entryCok Q.down).M)
    (nulls R (s.entryCok Z.down).M C.M)
  intro f
  rw [nativeNulls_eq_range R (s.entryCok Z.down).M (s.entryCok Q.down).M,
      nativeNulls_eq_range R (s.entryCok Z.down).M C.M]
  exact post_mem_range_iff R (s.entryCok Z.down).M e f

omit [IsNoetherianRing R] in
/-- On the specific label chosen by the original ambient presentation, the
same ordinary isomorphism and its inverse act on all native incoming stable
Hom modules. The forward read is marked at the original closed coker map.
This is not an injection into an unspecified Periodic.Cat.W. -/
theorem originalPresentedCoker_stableIncoming21 (a : Affine F) (d : ℕ)
    (hcard : Fintype.card I = d + 1) (C : Coh R)
    (hCM : Subsingleton C.M ∨
      _root_.HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.AtLeast R C.M d) :
    ∃ Q : Z2.Label F, ∃ e : (s.entryCok Q.down).M ≃ₗ[R] C.M,
      ∃ E : ∀ Z : Z2.Label F,
        StableHom R (s.entryCok Z.down).M (s.entryCok Q.down).M ≃ₗ[R]
          StableHom R (s.entryCok Z.down).M C.M,
      (∀ (Z : Z2.Label F) (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Z Q 0),
        E Z ((nulls R (s.entryCok Z.down).M (s.entryCok Q.down).M).mkQ
            (s.onLiteralClosedCoker31 x)) =
          (nulls R (s.entryCok Z.down).M C.M).mkQ
            (e.toLinearMap.comp (s.onLiteralClosedCoker31 x))) ∧
      (∀ (Z : Z2.Label F) (u : (s.entryCok Z.down).M →ₗ[R] C.M),
        (E Z).symm ((nulls R (s.entryCok Z.down).M C.M).mkQ u) =
          (nulls R (s.entryCok Z.down).M (s.entryCok Q.down).M).mkQ
            (e.symm.toLinearMap.comp u)) ∧
      (∀ (Z : Z2.Label F) (w : StableHom R (s.entryCok Z.down).M C.M),
        ∃ x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Z Q 0,
          E Z ((nulls R (s.entryCok Z.down).M (s.entryCok Q.down).M).mkQ
            (s.onLiteralClosedCoker31 x)) = w) := by
  classical
  obtain ⟨T⟩ : Nonempty (s.AmbientPresentationOfCoh31 C) := by
    rcases hCM with h | h
    · exact s.ambientPresentationOfZero31 C h
    · exact s.ambientPresentationOfDepth31 a d hcard C h
  obtain ⟨Q, ⟨e⟩⟩ := s.actualEntryCokOfAmbientPresentation31 C T
  refine ⟨Q, e, fun Z => presentedPostStable21 s Z Q C e, ?_, ?_, ?_⟩
  · intro Z x
    rfl
  · intro Z u
    rfl
  · intro Z w
    obtain ⟨u, rfl⟩ := (nulls R (s.entryCok Z.down).M C.M).mkQ_surjective w
    obtain ⟨x, hx⟩ : ∃ x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Z Q 0,
        s.onLiteralClosedCoker31 x = e.symm.toLinearMap.comp u := by
      apply s.originalLiteralCoker_lift31
      exact a.nonzerodivisor
    refine ⟨x, ?_⟩
    change (nulls R (s.entryCok Z.down).M C.M).mkQ
      (e.toLinearMap.comp (s.onLiteralClosedCoker31 x)) = _
    rw [hx]
    apply congrArg (nulls R (s.entryCok Z.down).M C.M).mkQ
    exact LinearMap.ext (fun z => e.apply_symm_apply (u z))

#print axioms originalPresentedCoker_stableIncoming21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
