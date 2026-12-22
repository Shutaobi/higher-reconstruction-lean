import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorWord31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamFaces31
import HigherReconstruction.DiagonalWalkMappedFollowingRows31

/-! At the final anchor of a pure-left word, the original seam
has an empty right tail. Its actual following vector has one
terminal entry and no binary entry. With the sign from the
H-after-differential term, its terminal sum is the original
pure-left coefficient, not a mixed coefficient. -/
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

theorem originalResidueGraphLastPureLeftAnchor_word31
    (P : Table.Walk (G) (.inl ()) (.inl ())) :
    originalResidueGraphLeftAnchorWord31 S (Table.Walk.nil (L:=(LC)) ()) P
      (Table.Walk.nil (L:=(D)) (K₀)) =
    P.append (Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val
      (Table.Walk.nil (L:=(G)) (Sum.inr (K₀)))) := rfl

def originalResidueGraphLastPureLeftFollowingRows31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) :
    List (((G).hom (.inr (K₀)) (.inl ())).X (P.deg+r)) ×
      List (((G).hom (.inr (K₀)) (.inl ())).X (P.deg+r)) :=
  nativeFollowingFaceRows31 (n:=P.deg+r) f P (p:=0) (Table.Graph.seam (F) ()).val
    (Table.Walk.nil (L:=(G)) (Sum.inr (K₀))) (by rw [deg_nil]; omega)

theorem originalResidueGraphLastPureLeftFollowingRows_read31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) :
    originalResidueGraphLastPureLeftFollowingRows31 S f P =
      ([],[-twist (P.deg+r)
        (show ((G).hom (.inr (K₀)) (.inl ())).X (P.deg+r) from f (x:=.inl ()) (y:=.inl ()) (n:=P.deg+r) P rfl)]) :=
  congrArg (fun v : ((G).hom (.inr (K₀)) (.inl ())).X (P.deg+r) =>
    (([] : List (((G).hom (.inr (K₀)) (.inl ())).X (P.deg+r))),[v]))
    (originalResidueGraph_seam_final31 S f P)

theorem originalResidueGraphLastPureLeftTerminal_Hδ31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) :
    twist (P.deg+r) (-(originalResidueGraphLastPureLeftFollowingRows31 S f P).2.sum) =
      (show ((G).hom (.inr (K₀)) (.inl ())).X (P.deg+r) from f (x:=.inl ()) (y:=.inl ()) (n:=P.deg+r) P rfl) := by
  simp only [originalResidueGraphLastPureLeftFollowingRows_read31,List.sum_cons,List.sum_nil,
    add_zero,neg_neg]
  by_cases h : (P.deg+r)%2=0 <;> simp [twist,h]

#print axioms originalResidueGraphLastPureLeftAnchor_word31
#print axioms originalResidueGraphLastPureLeftFollowingRows_read31
#print axioms originalResidueGraphLastPureLeftTerminal_Hδ31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
