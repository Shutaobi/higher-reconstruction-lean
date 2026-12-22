import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31

/-! The arity-zero test at the frozen mixed seam uses the actual
closed identity of κ, not an independently chosen element of
the mixed Hom. Its two evaluations are the original unit laws. -/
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
      (Table.Graph.seam (F) ()).val b = b :=
  (S.supported.dg.unit b).1

theorem originalResidueGraph_target_after_seam31 {p : ℤ}
    (a : (S.supported.dg.hom (K₀) (K₀)).X p) :
    (G).m (a:=.inr (K₀)) (b:=.inl ()) (c:=.inl ()) (add_zero p)
      a (Table.Graph.seam (F) ()).val = a :=
  (S.supported.dg.unit a).2

#print axioms originalResidueGraph_seam_after_source31
#print axioms originalResidueGraph_target_after_seam31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
