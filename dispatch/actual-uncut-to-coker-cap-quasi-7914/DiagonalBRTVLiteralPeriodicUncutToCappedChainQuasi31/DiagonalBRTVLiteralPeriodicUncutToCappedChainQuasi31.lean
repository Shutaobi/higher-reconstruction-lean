import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutToCappedAugComp31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutAugQuasi31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceCappedQuasi31
import HigherReconstruction.DiagonalBRTVNativeCochainQuasiCancelRight31

/-! The original raw projection to its own finite Coker cap is quasi.
Both augmentations are to the same actual stalk. This is not a
quasi-isomorphism assertion for the zero-cap brutal cutoff, and the
infinite source is not an object of the bounded localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita BoundedCoh DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool)

theorem actualLiteralFreeSourceUncutToCapped_quasi31 (n : ℕ) :
    Quasi (actualLiteralFreeSourceUncutToCappedChain31 s Q a initial n) := by
  refine actualNativeCochainQuasiCancelRight31
    (actualLiteralFreeSourceUncutToCappedChain31 s Q a initial n)
    (actualLiteralFreeSourceCappedAug31 s Q a initial n)
    (actualLiteralFreeSourceCappedAug_quasi31 s Q a initial n) ?_
  rw [actualLiteralFreeSourceUncutToCapped_aug_comp31 s Q a initial n]
  exact actualLiteralFreeSourceUncutAug_quasi31 s Q a initial

#print axioms actualLiteralFreeSourceUncutToCapped_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
