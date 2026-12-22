import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerPushoutR21
import HigherReconstruction.DiagonalBRTVLiteralClosedOddShiftInclNatural21

/-! The actual extension across the original Test inclusion into the
original signed free middle for T. It is the ordinary pushout
descendant of j_T and the actual odd block, not a Frobenius existence
assumption and not yet a statement of a distinguished triangle. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalStandardClosedCokerFrobeniusExtension21
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) :
    {ℓ : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R]
        (s.literalShiftFreeCoh31 T.down).M //
      (∀ y, ℓ (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) =
        literalShiftInclR31 s T.down y) ∧
      (∀ z, ℓ (literalStandardClosedCokerBottomR21 s a z) =
        literalClosedOddFreeShiftMapR21 s a z)} := by
  apply Classical.choice
  obtain ⟨ℓ,hℓ,_⟩ := literalStandardClosedCoker_isPushoutR21 s a
    (literalShiftInclR31 s T.down) (literalClosedOddFreeShiftMapR21 s a)
    (fun x => (literalSignedShiftIncl_closedOddMap_natural21 s a x).symm)
  exact ⟨⟨ℓ,hℓ⟩⟩

#print axioms literalStandardClosedCokerFrobeniusExtension21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
