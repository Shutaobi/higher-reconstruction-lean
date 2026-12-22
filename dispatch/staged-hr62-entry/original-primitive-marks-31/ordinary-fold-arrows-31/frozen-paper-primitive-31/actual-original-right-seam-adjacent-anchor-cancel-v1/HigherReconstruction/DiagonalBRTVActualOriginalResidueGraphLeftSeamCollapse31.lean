import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamFaces31

/-! In the original residue graph, collapse the last pure κ letter
with the inserted seam. The resulting mixed letter is the same
degree-p coefficient. This is the opposite orientation from the
checked collapse of the seam with a right letter. -/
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

theorem originalResidueGraph_left_before_seam_collapse31
    (f : TermsAt (G) r) (V : Table.Walk (G) (.inl ()) (.inl ()))
    (a : (S.supported.dg.hom (K₀) (K₀)).X p)
    (W : Table.Walk (G) (.inr Y) (.inr (K₀)))
    (h : V.deg+(p-1+(0-1+W.deg))+r+1=n) :
    collapse f V (p:=p) (q:=0) (d:=.inl ()) (u₀:=.inr (K₀))
      (show ((G).hom (.inl ()) (.inl ())).X p from a) (Table.Graph.seam (F) ()).val W h =
      twist (V.deg+r+(p-1)) (Slot f V W (p:=p) (by omega)
        (show ((G).hom (.inr (K₀)) (.inl ())).X p from a)) := by
  let e₀ := (Table.Graph.seam (F) ()).val
  let a₀ : ((G).hom (.inl ()) (.inl ())).X p := a
  have transport (s : ℤ) (e : p+0=s)
      (h₀ : V.deg+((p+0)-1+W.deg)+r=n) (h₁ : V.deg+(s-1+W.deg)+r=n) :
      Slot f V W (p:=p+0) h₀ ((G).m (a:=.inr (K₀)) (b:=.inl ()) (c:=.inl ()) rfl a₀ e₀) =
        Slot f V W (p:=s) h₁ ((G).m (a:=.inr (K₀)) (b:=.inl ()) (c:=.inl ()) e a₀ e₀) := by
    subst s
    rfl
  have hu : (G).m (a:=.inr (K₀)) (b:=.inl ()) (c:=.inl ()) (add_zero p) a₀ e₀ =
      (show ((G).hom (.inr (K₀)) (.inl ())).X p from a) :=
    originalResidueGraph_target_after_seam31 S a
  have hs := (transport p (add_zero p) (by omega) (by omega)).trans (slot_congr f V W hu)
  unfold collapse
  exact congrArg (twist (V.deg+r+(p-1))) hs

#print axioms originalResidueGraph_left_before_seam_collapse31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
