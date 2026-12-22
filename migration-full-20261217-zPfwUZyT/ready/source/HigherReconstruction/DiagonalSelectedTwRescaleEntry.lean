import HigherReconstruction.DiagonalSelectedTwRescaleCok
import HigherReconstruction.DiagonalBRTVOrdCoker
/-!
# Orlov and the inverse-cokernel normalization on a second presentation
The very same singularity model, the very same comparison at the
first equation, and the computed change on actual finite matrices.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
open MvPowerSeries FormalDiagonalHessian BRTV DiagonalWeights
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Z2
open scoped Classical
variable {k R I J : Type} [Field k] [CommRing R] [Algebra k R]
    {F : P k I} {G : P k J} {s : Fibre k R F} {t : Fibre k R G}
    (a : Lift s t)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 8000
variable [Fintype I] [Fintype J] {S : Singularity k R}
    (O : Orlov s S (ordinary F)) (nz : F ≠ 0)

def adjusted : Orlov t S (ordinary G) where
  forward _ := (O.forward (affine nz)).trans a.route

theorem normalized (h : O.Entry) : (a.adjusted O nz).Entry := by
  intro g Q
  rw [← a.factor_right Q]
  let X := a.back.factor Q
  obtain ⟨m⟩ := S.coh.matching (X:=s.entryCok X) (Y:=t.entryCok (a.factor X))
    (a.entryIso X)
  exact ⟨ULift.up X,
    (O.forward (affine nz)).replete m (Table.Match.refl _ _) (h (affine nz) X),
    a.marked (ULift.up X)⟩

#print axioms adjusted
#print axioms normalized
end HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
end
