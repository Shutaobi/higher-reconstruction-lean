import HigherReconstruction.DiagonalBRTVFoldEntryClosedForm31
import HigherReconstruction.DiagonalBRTVFibreFoldClosedCokerArrow31

/-! Naturality of the already-used Fold/entry cokernel identification.
Both arrows in the square come from the same actual closed raw arrow.
This does not identify arbitrary original Orlov routes on homs. -/
noncomputable section

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
open PointRecovery PointRecovery.Morita Characteristic.Upper

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {X Y : Probe (P k I) (curvature F)}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem isoCok31_mk (X : Probe (P k I) (curvature F)) (z : X.obj.part 0) :
    s.isoCok X ((LinearMap.range (Fold.d₁ X)).mkQ z) =
      (LinearMap.range (Z2.fold X).d₁).mkQ (Z2.selectIso X 0 z) := rfl

theorem foldEntryCoker_naturality31 (f : Ar X Y 0) (hf : (H X Y).d 0 f = 0) :
    (s.isoCok Y).toLinearMap.comp (s.foldClosedCokerMap31 f hf) =
      (s.onLiteralClosedCoker31 (foldEntryClosed31 f hf)).comp
        (s.isoCok X).toLinearMap := by
  apply LinearMap.ext
  intro q
  obtain ⟨z,rfl⟩ := (LinearMap.range (Fold.d₁ X)).mkQ_surjective q
  change s.isoCok Y (s.foldClosedCokerMap31 f hf ((LinearMap.range (Fold.d₁ X)).mkQ z)) =
    s.onLiteralClosedCoker31 (foldEntryClosed31 f hf)
      (s.isoCok X ((LinearMap.range (Fold.d₁ X)).mkQ z))
  rw [s.foldClosedCokerMap31_mk, s.isoCok31_mk, s.isoCok31_mk, s.onLiteralClosedCoker_mk31]
  exact congrArg ((LinearMap.range (Z2.fold Y).d₁).mkQ) (foldEntryClosed31_even f hf z)

#print axioms isoCok31_mk
#print axioms foldEntryCoker_naturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
