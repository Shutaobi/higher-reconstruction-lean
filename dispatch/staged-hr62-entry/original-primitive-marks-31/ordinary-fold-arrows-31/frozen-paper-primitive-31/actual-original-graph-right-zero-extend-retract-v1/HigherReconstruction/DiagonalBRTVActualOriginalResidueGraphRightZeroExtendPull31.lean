import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightZeroExtendCochain31
import HigherReconstruction.DiagonalWalkActualCochainRestriction31

/-! The original right restriction has the existing, literal
degreewise right inverse. No assertion that zero-extension
commutes with the differential is used here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "D" => S.supported.dg

theorem originalResidueGraphRightZeroExtend_pull31 (r : ℤ)
    (f : multilinearTerms31 (D) r) :
    actualWalkPull31.{u,u,u+1,u+1} (Hoch.right_total (F)) r
      (originalResidueGraphRightZeroExtend31 S r f) = f := by
  let A : (D).Embedding (G) := Table.Graph.right (F)
  let q : Total A := Hoch.right_total (F)
  let b : multilinearTerms31 (G) r := originalResidueGraphRightZeroExtend31 S r f
  apply Subtype.ext
  funext X Y W
  let n := W.deg+r
  change rawCoeff31 (rawPull31 q r b.val) W (rfl : W.deg+r=n) =
    rawCoeff31 f.val W (rfl : W.deg+r=n)
  apply (q X Y n).injective
  have hFit := rawPull31_fits q b.val W (rfl : W.deg+r=n)
  have hExt :
      rawCoeff31 b.val (W.map A) (by rw [deg_map]; rfl) =
        A.push X Y n (rawCoeff31 f.val W rfl) :=
    originalResidueGraphRightZeroExtend31_map S f W (rfl : W.deg+r=n)
  exact hFit.trans hExt

#print axioms originalResidueGraphRightZeroExtend_pull31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
