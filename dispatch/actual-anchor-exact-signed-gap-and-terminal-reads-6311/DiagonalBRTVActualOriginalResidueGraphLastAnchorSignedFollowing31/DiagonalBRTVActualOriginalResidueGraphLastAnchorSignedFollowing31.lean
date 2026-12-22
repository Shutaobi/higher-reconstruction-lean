import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLastPureLeftAnchorTerminal31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamHomotopySigns31

/-! Exact final seam-facing value with the whole original left
prefix fixed. The contribution comes from the actual native
following vector on the literal right remainder. Empty and
nonempty right remainders retain their different face kinds. -/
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
local notation "I" => Table.Graph.left (F)
local notation "D" => S.supported.dg

def originalResidueGraphLastAnchorFollowingRows31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) (U : Table.Walk (D) Y (K₀))
    (h : P.deg+U.deg+r=n) :
    List (((G).hom (.inr Y) (.inl ())).X n) × List (((G).hom (.inr Y) (.inl ())).X n) :=
  nativeFollowingFaceRows31 (n:=n) f P (p:=0) (Table.Graph.seam (F) ()).val
    (U.map (J)) (by rw [deg_map]; omega)

def originalResidueGraphLastAnchorSignedFollowing31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) (U : Table.Walk (D) Y (K₀))
    (h : P.deg+U.deg+r=n) : ((G).hom (.inr Y) (.inl ())).X n :=
  let R₀ := originalResidueGraphLastAnchorFollowingRows31 S f P U h
  twist (P.deg+r) (-(R₀.1.sum+R₀.2.sum))

theorem originalResidueGraphLastAnchorSignedFollowing_pure31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) :
    originalResidueGraphLastAnchorSignedFollowing31 S f P (Table.Walk.nil (L:=(D)) (K₀))
      (by rw [deg_nil,add_zero]) =
      (show ((G).hom (.inr (K₀)) (.inl ())).X (P.deg+r) from
        f (x:=.inl ()) (y:=.inl ()) (n:=P.deg+r) P rfl) := by
  let R₀ := originalResidueGraphLastPureLeftFollowingRows31 S f P
  have e : R₀.1.sum=0 := by
    dsimp only [R₀]
    simp only [originalResidueGraphLastPureLeftFollowingRows_read31,List.sum_nil]
  change twist (P.deg+r) (-(R₀.1.sum+R₀.2.sum)) = _
  rw [e,zero_add]
  exact originalResidueGraphLastPureLeftTerminal_Hδ31 S f P

theorem originalResidueGraphLastAnchorSignedFollowing_mixed31 {B : S.supported.Obj}
    (f : TermsAt (G) r) (P : Table.Walk (G) (.inl ()) (.inl ()))
    (b : ((D).hom B (K₀)).X q) (U : Table.Walk (D) Y B)
    (h : P.deg+(Table.Walk.cons (p:=q) b U).deg+r=n) :
    originalResidueGraphLastAnchorSignedFollowing31 S f P (Table.Walk.cons (p:=q) b U) h =
      f (originalResidueGraphOldRightPrefix31 S P b U) (by
        rw [originalResidueGraphOldRightPrefix31,deg_append,deg_cons,deg_map]
        simpa only [deg_cons] using h) := by
  let W : Table.Walk (G) (.inr Y) (.inr B) := U.map (J)
  let R₀ : Table.Walk (G) (.inr Y) (.inr (K₀)) :=
    Table.Walk.cons (p:=q) (show ((G).hom (.inr B) (.inr (K₀))).X q from b) W
  have hW : W.deg=U.deg := deg_map (J) U
  have h₁ : P.deg+(0-1+(q-1+W.deg))+r+1=n := by
    rw [hW]
    rw [deg_cons] at h
    omega
  have h₂ : P.deg+(0-1+R₀.deg)+r+1=n := h₁
  have e := following_eq_nativeFaceRows31 (n:=n) f P (p:=0) (Table.Graph.seam (F) ()).val R₀ h₂
  calc
    _ = twist (P.deg+r) (-(following (n:=n) f P (p:=0) (Table.Graph.seam (F) ()).val R₀ h₂)) :=
      (congrArg (fun z : ((G).hom (.inr Y) (.inl ())).X n => twist (P.deg+r) (-z)) e).symm
    _ = _ := originalResidueGraph_seam_following_homotopy_sign31 S f P b W h₁

#print axioms originalResidueGraphLastAnchorSignedFollowing31
#print axioms originalResidueGraphLastAnchorSignedFollowing_pure31
#print axioms originalResidueGraphLastAnchorSignedFollowing_mixed31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
