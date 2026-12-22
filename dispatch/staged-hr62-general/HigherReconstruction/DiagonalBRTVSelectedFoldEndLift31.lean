import HigherReconstruction.DiagonalBRTVSelectedKoszulProjection31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerLift31

/-! Every genuine endomorphism of the original selected cokernel has a
closed literal lift on the same E_Q. Its two ordinary realizations
satisfy the exact naturality equation with the original Fold iso. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open DiagonalMixed
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (hb : Splits F b)
set_option maxHeartbeats 850000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def selectedFoldEndOnEntry31
    (f : (s.cokernel (point hb)).M →ₗ[R] (s.cokernel (point hb)).M) :
    (s.entryCok (selectedLiteralFold31 hb).down).M →ₗ[R] (s.entryCok (selectedLiteralFold31 hb).down).M :=
  (s.isoCok (point hb)).toLinearMap.comp
    (f.comp (s.isoCok (point hb)).symm.toLinearMap)

theorem selectedFoldEndOnEntry_square31
    (f : (s.cokernel (point hb)).M →ₗ[R] (s.cokernel (point hb)).M) :
    (selectedFoldEndOnEntry31 s hb f).comp (s.isoCok (point hb)).toLinearMap =
      (s.isoCok (point hb)).toLinearMap.comp f := by
  apply LinearMap.ext
  intro x
  change s.isoCok (point hb) (f ((s.isoCok (point hb)).symm (s.isoCok (point hb) x))) =
    s.isoCok (point hb) (f x)
  rw [LinearEquiv.symm_apply_apply]

theorem selectedFoldEnd_closed_lift31 (hnz : Function.Injective (fun p : P k I => F*p))
    (f : (s.cokernel (point hb)).M →ₗ[R] (s.cokernel (point hb)).M) :
    ∃ x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap
        (selectedLiteralFold31 hb) (selectedLiteralFold31 hb) 0,
      s.onLiteralClosedCoker31 x = selectedFoldEndOnEntry31 s hb f ∧
      (s.onLiteralClosedCoker31 x).comp (s.isoCok (point hb)).toLinearMap =
        (s.isoCok (point hb)).toLinearMap.comp f := by
  obtain ⟨x,hx⟩ := originalLiteralCoker_lift31 s hnz (selectedFoldEndOnEntry31 s hb f)
  exact ⟨x,hx,hx ▸ selectedFoldEndOnEntry_square31 s hb f⟩

#print axioms selectedFoldEndOnEntry_square31
#print axioms selectedFoldEnd_closed_lift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
