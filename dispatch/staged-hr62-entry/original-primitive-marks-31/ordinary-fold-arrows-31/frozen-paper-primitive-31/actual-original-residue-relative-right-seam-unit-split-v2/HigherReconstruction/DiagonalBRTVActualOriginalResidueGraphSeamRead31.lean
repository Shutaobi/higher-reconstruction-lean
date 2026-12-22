import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31

/-! Read the existing closed graph seam as the literal coefficient
identity, independently of products. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

theorem originalResidueGraph_seam_val31 :
    (Table.Graph.seam (F) ()).val = S.supported.dg.id (K₀) := rfl

#print axioms originalResidueGraph_seam_val31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
