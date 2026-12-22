import HigherReconstruction.DiagonalWalkAdjacentSeamSignPair31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphAdjacentSeamAnchorReads31

/-! The same signed actual adjacent-anchor pair, now formed only
after each native coefficient has been read in its fixed fiber. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {p r n : ℤ} {Y : S.supported.Obj}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

theorem originalResidueGraph_adjacent_seam_anchors_cancel31
    (f : TermsAt (G) r) (V : Table.Walk (G) (.inl ()) (.inl ()))
    (a : (S.supported.dg.hom (K₀) (K₀)).X p)
    (W : Table.Walk (G) (.inr Y) (.inr (K₀)))
    (h : V.deg+(p-1+W.deg)+r=n) :
    twist (V.deg+(p-1)+r-1) (originalResidueGraphAdjacentLeftCollapseAt31 S f V a W h) +
      twist (V.deg+r-1) (originalResidueGraphAdjacentRightCollapseAt31 S f V a W h) = 0 := by
  exact nativeAdjacentSeamSignPair31 (A:=((G).hom (.inr Y) (.inl ())).X n)
    (V.deg+(p-1)+r-1) (V.deg+r-1) (V.deg+r+(p-1)) (V.deg+r+(0-1))
    (originalResidueGraphAdjacentLeftCollapseAt31 S f V a W h)
    (originalResidueGraphAdjacentRightCollapseAt31 S f V a W h)
    (originalResidueGraphAdjacentMixedSlotAt31 S f V a W h)
    (by omega) (by omega)
    (originalResidueGraphAdjacentLeftCollapseAt_read31 S f V a W h)
    (originalResidueGraphAdjacentRightCollapseAt_read31 S f V a W h)

#print axioms originalResidueGraph_adjacent_seam_anchors_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
