import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightKernelRead31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeadingSeamFront31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorWord31

/-! The boundary at the first ordered anchor vanishes in the
literal actual right kernel. Here the entirely right tail is
exactly ((V.map F).append U).map right, with the original V,U. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {Y : S.supported.Obj} {s t : Unit} {p q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S
local notation "LC" => Table.single (S.supported.dg.atLabel (K₀))
local notation "J" => Table.Graph.right (F)
local notation "D" => S.supported.dg

theorem originalResidueGraphFirstAnchorFront_rightKernel_zero31
    (f : multilinearTerms31 (G) r)
    (hf : actualWalkPull31.{u,u,u+1,u+1} (Hoch.right_total (F)) r f=0)
    (V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀)) :
    let U₀ := (V.map (F)).append U
    let W := U₀.map (J)
    let P := Table.Walk.nil (L:=(G)) (Sum.inl ())
    let A := originalResidueGraphLeftAnchorWord31 S V P U
    twist (r-1) (Table.Walk.front (L:=(G)) (n:=W.deg+r) (rawCoeff31 f.val) A (by
      have hd : A.deg=0-1+W.deg := rfl
      rw [hd]
      omega)) = 0 := by
  intro U₀ W P A
  have h₀ : U₀.deg+r=W.deg+r := (congrArg (·+r) (deg_map (J) U₀)).symm
  have hz : rawCoeff31 f.val W rfl=0 := originalResidueGraphRightKernel_read31 S f hf U₀ h₀
  change twist (r-1) (originalResidueGraphLeadingSeamFront31 S (rawCoeff31 f.val) W) = 0
  rw [originalResidueGraphLeadingSeamFront_normalized31,hz,neg_zero]

#print axioms originalResidueGraphFirstAnchorFront_rightKernel_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
