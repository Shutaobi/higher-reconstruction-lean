import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkFinalFaceSignedPrefix31

/-! The old terminal right face cancels its partner after inserting
the literal mixed seam. The tail is the same native right word;
only the one prefix value needed by the two final faces is read. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {p q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

private abbrev originalResidueGraphRightFinalOld31 {B X : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (U : Table.Walk S.supported.dg X B) : Table.Walk (G) (.inr X) (.inl ()) :=
  V.append (.cons (show ((G).hom (.inr B) (.inl ())).X q from b)
    (U.map (Table.Graph.right (F))))

private abbrev originalResidueGraphRightFinalNew31 {B X : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (U : Table.Walk S.supported.dg X B) : Table.Walk (G) (.inr X) (.inl ()) :=
  V.append (.cons (Table.Graph.seam (F) ()).val
    (.cons (show ((G).hom (.inr B) (.inr (K₀))).X q from b)
      (U.map (Table.Graph.right (F)))))

private theorem originalResidueGraphRightFinal_degree31 {B X : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (U : Table.Walk S.supported.dg X B) (r : ℤ) :
    (originalResidueGraphRightFinalOld31 S V b U).deg+(r-1) =
      (originalResidueGraphRightFinalNew31 S V b U).deg+r := by
  simp only [originalResidueGraphRightFinalOld31,originalResidueGraphRightFinalNew31,
    deg_append,deg_cons]
  omega

theorem originalResidueGraph_seam_right_existing_final_cancel31 {B X Y : S.supported.Obj}
    (f : TermsAt (G) r) (g : TermsAt (G) (r-1)) (V : Table.Walk (G) (.inl ()) (.inl ()))
    (b : (S.supported.dg.hom B (K₀)).X q) (U : Table.Walk S.supported.dg X B)
    (c : (S.supported.dg.hom Y X).X p)
    (hread : g (originalResidueGraphRightFinalOld31 S V b U)
        (originalResidueGraphRightFinal_degree31 S V b U r) =
      twist (V.deg+r-1) (f (originalResidueGraphRightFinalNew31 S V b U) rfl))
    (h : (originalResidueGraphRightFinalOld31 S V b U).deg+(p-1+0)+(r-1)+1=n) :
    finalFace (p:=p) (n:=n) g (originalResidueGraphRightFinalOld31 S V b U)
        (show ((G).hom (.inr Y) (.inr X)).X p from c) h +
      twist (V.deg+r) (finalFace (p:=p) (n:=n) f (originalResidueGraphRightFinalNew31 S V b U)
        (show ((G).hom (.inr Y) (.inr X)).X p from c) (by
          calc
            (originalResidueGraphRightFinalNew31 S V b U).deg+(p-1+0)+r+1 =
                ((originalResidueGraphRightFinalNew31 S V b U).deg+r)+(p-1+0)+1 := by omega
            _ = ((originalResidueGraphRightFinalOld31 S V b U).deg+(r-1))+(p-1+0)+1 :=
              congrArg (fun t : ℤ => t+(p-1+0)+1)
                (originalResidueGraphRightFinal_degree31 S V b U r).symm
            _ = n := by omega)) = 0 := by
  have hv := finalFace_signedPrefix_cancel31 f g
    (originalResidueGraphRightFinalOld31 S V b U) (originalResidueGraphRightFinalNew31 S V b U)
    (show ((G).hom (.inr Y) (.inr X)).X p from c) (V.deg+r-1)
    (originalResidueGraphRightFinal_degree31 S V b U r) hread h
  have he : V.deg+r-1+1=V.deg+r := by omega
  rw [he] at hv
  exact hv

#print axioms originalResidueGraph_seam_right_existing_final_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
