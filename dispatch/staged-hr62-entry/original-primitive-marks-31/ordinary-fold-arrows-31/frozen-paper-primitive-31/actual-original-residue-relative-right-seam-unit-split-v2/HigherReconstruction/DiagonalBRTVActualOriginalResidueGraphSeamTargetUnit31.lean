import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamRead31

/-! A pure κ arrow acts on the original mixed seam by the native
right unit, using the checked target action. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

theorem originalResidueGraph_target_after_seam31 {p : ℤ}
    (a : (S.supported.dg.hom (K₀) (K₀)).X p) :
    (G).m (a:=.inr (K₀)) (b:=.inl ()) (c:=.inl ()) (add_zero p)
      a (Table.Graph.seam (F) ()).val = a := by
  rw [originalResidueGraph_seam_val31 S]
  have hu : S.supported.dg.m (add_zero p) a (S.supported.dg.id (K₀)) = a :=
    (S.supported.dg.unit a).2
  exact (originalResidueGraph_targetAction31 S (X:=(K₀)) (i:=p) (j:=0) (n:=p)
    (add_zero p) a (S.supported.dg.id (K₀))).trans hu

#print axioms originalResidueGraph_target_after_seam31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
