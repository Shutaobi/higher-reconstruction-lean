import HigherReconstruction.DiagonalBRTVLiteralCokerSaturationExtension21
import HigherReconstruction.DiagonalBRTVLiteralCokerStableRetractRefit21
import HigherReconstruction.DiagonalBRTVLiteralSameTargetKernelStableRetract21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftNewQuotientCompare21

/-! The free-middle quotient rule for the same literal Coker
saturation. The supplied exact row is not replaced. Retarget the
standard signed row to its given quotient B and apply the actual
same-target kernel retraction through the original projective.
The old degree-minus-one graded retraction returns the B-label. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita PointRecovery.Morita.Z2
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
universe u

private def literalCokerRetargetSignedSlice21
    {R : Type u} [CommRing R] {A J S B : Coh R}
    (row : Slice R A.M J.M S.M) (e : S.M ≃ₗ[R] B.M) :
    Slice R A.M J.M B.M where
  i := row.i
  p := e.toLinearMap.comp row.p
  inj := row.inj
  onto := e.surjective.comp row.onto
  exactness := fun z =>
    (show e (row.p z) = 0 ↔ row.p z = 0 from
      ⟨fun h => e.injective (h.trans (map_zero e).symm),
        fun h => (congrArg (fun x : S.M => e x) h).trans (map_zero e)⟩).trans
      (row.exactness z)

variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F)
private abbrev literalCokerSaturationFreeTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalCokerSaturationFreeTable21 F

theorem literalCokerOrdinaryIsoSaturation_freeQuotient21 (aAff : Affine F)
    (d : ℕ) (hcard : Fintype.card I = d+1) (pred : Z2.Label F → Prop)
    (hsplit : ∀ {Q T : Z2.Label F} {n : ℤ}, (ℒ).GrSplit Q T n → pred T → pred Q)
    {A J B : Coh R} (row : Slice R A.M J.M B.M)
    (hFree : Module.Free R J.M) (hB : Subsingleton B.M ∨ Depth.AtLeast R B.M d)
    (hA : literalCokerOrdinaryIsoSaturation21 s pred A) :
    literalCokerOrdinaryIsoSaturation21 s pred B := by
  obtain ⟨V,⟨eV⟩⟩ := literalOrdinaryCokerCoverOfMCMDepth21 s aAff d hcard B hB
  let Q : Z2.Label F := ULift.up (Factor.literalSuspendFactor31 V.down)
  let C := s.entryCok Q.down
  let K := s.literalShiftFreeCoh31 Q.down
  let S := s.entryCok (Factor.literalSuspendFactor31 Q.down)
  let u : S.M ≃ₗ[R] B.M := (literalDoubleSuspendCokerR21 s V.down).trans eV
  let top : Slice R C.M K.M S.M := literalSignedShiftSlice21 s Q aAff
  let topB : Slice R C.M K.M B.M := literalCokerRetargetSignedSlice21 top u
  letI : Module.Projective R K.M := literalShiftFreeCoh_projective21 s Q.down
  letI : Module.Free R J.M := hFree
  letI : Module.Projective R J.M := inferInstance
  have hCA : literalOriginalCokerStableRetract21 C A :=
    literalSameTargetProjectiveSlices_kernelStableRetract21 topB row
  obtain ⟨T,hT,⟨eT⟩⟩ := hA
  have hQT : (ℒ).GrSplit Q T 0 :=
    literalCokerGrSplit_zero_of_refitStableRetract21 s aAff (LinearEquiv.refl R C.M) eT hCA
  have hQ : pred Q := hsplit hQT hT
  have hShift : (ℒ).Shift Q V 1 := literalSignedSuspension_isShiftOne21 φ₀ V.down
  have hVQ : (ℒ).GrSplit V Q (-1) := by
    obtain ⟨j,p,_,hp⟩ := hShift
    exact ⟨p,j,hp⟩
  exact ⟨V,hsplit hVQ hQ,⟨eV⟩⟩

#print axioms literalCokerOrdinaryIsoSaturation_freeQuotient21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
