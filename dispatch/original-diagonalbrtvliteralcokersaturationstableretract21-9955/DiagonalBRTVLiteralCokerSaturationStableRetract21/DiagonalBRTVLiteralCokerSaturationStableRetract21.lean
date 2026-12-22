import HigherReconstruction.DiagonalBRTVLiteralCokerSaturationExtension21
import HigherReconstruction.DiagonalBRTVLiteralCokerStableRetractRefit21

/-! The stable-retract rule for exactly the original ordinary-Coker
saturation used in the extension rule. Present only the actual left
MCM module, lift the given projective-defect retraction to the
literal degree-zero split, and retain the stated right witness. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
    [IsLocalRing R] {F : P k I} (s : Fibre k R F)

theorem literalCokerOrdinaryIsoSaturation_retract21 (aAff : Affine F)
    (d : ℕ) (hcard : Fintype.card I = d+1) (pred : Z2.Label F → Prop)
    (hsplit : ∀ {Q T : Z2.Label F} {n : ℤ},
      (Z2.literal (algebraMap k (P k I)) F).dg.GrSplit Q T n → pred T → pred Q)
    {A B : Coh R} (hA : Subsingleton A.M ∨ Depth.AtLeast R A.M d)
    (h : literalOriginalCokerStableRetract21 A B)
    (hB : literalCokerOrdinaryIsoSaturation21 s pred B) :
    literalCokerOrdinaryIsoSaturation21 s pred A := by
  obtain ⟨Q,⟨eQ⟩⟩ := literalOrdinaryCokerCoverOfMCMDepth21 s aAff d hcard A hA
  obtain ⟨T,hT,⟨eT⟩⟩ := hB
  have hQT : (Z2.literal (algebraMap k (P k I)) F).dg.GrSplit Q T 0 :=
    literalCokerGrSplit_zero_of_refitStableRetract21 s aAff eQ eT h
  exact ⟨Q,hsplit hQT hT,⟨eQ⟩⟩

#print axioms literalCokerOrdinaryIsoSaturation_retract21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
