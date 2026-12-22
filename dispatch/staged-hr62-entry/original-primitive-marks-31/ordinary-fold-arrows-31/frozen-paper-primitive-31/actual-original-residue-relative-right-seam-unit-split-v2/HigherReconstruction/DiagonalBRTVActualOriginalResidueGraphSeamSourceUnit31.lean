import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamRead31

/-! The original mixed seam acts on the left of a right arrow
by the native left unit, using the checked source action. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

theorem originalResidueGraph_seam_after_source31 {X : S.supported.Obj} {q : ℤ}
    (b : (S.supported.dg.hom X (K₀)).X q) :
    (G).m (a:=.inr X) (b:=.inr (K₀)) (c:=.inl ()) (zero_add q)
      (Table.Graph.seam (F) ()).val b = b := by
  rw [originalResidueGraph_seam_val31 S]
  have hu : S.supported.dg.m (zero_add q) (S.supported.dg.id (K₀)) b = b :=
    (S.supported.dg.unit b).1
  exact (originalResidueGraph_sourceAction31 S (X:=X) (Y:=(K₀)) (i:=0) (j:=q) (n:=q)
    (zero_add q) (S.supported.dg.id (K₀)) b).trans hu

#print axioms originalResidueGraph_seam_after_source31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
