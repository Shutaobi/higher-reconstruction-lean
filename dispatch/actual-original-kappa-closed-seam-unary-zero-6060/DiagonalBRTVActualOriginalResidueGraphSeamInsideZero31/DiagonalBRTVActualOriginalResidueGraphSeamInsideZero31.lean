import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkRecursion

/-! The inserted literal seam has zero unary face in the original
right bar computation. This uses closedness of that very mark
and multilinearity in its slot, not merely an output degree. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

theorem originalResidueGraph_seam_inside_zero31 {X : S.supported.Obj}
    (f : TermsAt (G) r) (hf : Multilinear f)
    (V : Table.Walk (G) (.inl ()) (.inl ())) (W : Table.Walk (G) (.inr X) (.inr (K₀)))
    (h : V.deg+(0-1+W.deg)+r+1=n) :
    inside f V (Table.Graph.seam (F) ()).val W h = 0 := by
  have hslot : V.deg+((0+1)-1+W.deg)+r=n := by omega
  obtain ⟨M,hM⟩ := hf (p:=0+1) (n:=n) V W hslot
  have hd : ((G).hom (.inr (K₀)) (.inl ())).d 0 (Table.Graph.seam (F) ()).val = 0 :=
    (Table.Graph.seam (F) ()).property
  have hz : Slot f V W hslot (0 : ((G).hom (.inr (K₀)) (.inl ())).X (0+1)) = 0 :=
    (hM 0).trans (map_zero M)
  unfold inside
  calc
    _ = -twist (V.deg+r) (0 : ((G).hom (.inr X) (.inl ())).X n) :=
      congrArg (fun z : ((G).hom (.inr X) (.inl ())).X n => -twist (V.deg+r) z)
        ((slot_congr f V W hd).trans hz)
    _ = 0 := by simp [twist]

#print axioms originalResidueGraph_seam_inside_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
