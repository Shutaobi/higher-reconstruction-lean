import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkRecursion

/-! The original mixed/right binary slot read after inserting the
literal seam. The former mixed letter is now a right letter with
the same coefficient. The signed following face uses the same
mixed source-action product read back as a right arrow.
No unit face or termwise homotopy is invoked. -/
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

private abbrev originalResidueGraphRightBinaryPrefix31
    (V : Table.Walk (G) (.inl ()) (.inl ())) :
    Table.Walk (G) (.inr (K₀)) (.inl ()) :=
  V.append (Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val
    (Table.Walk.nil (L:=(G)) (Sum.inr (K₀))))

private theorem originalResidueGraphRightBinaryPrefix_deg31
    (V : Table.Walk (G) (.inl ()) (.inl ())) :
    (originalResidueGraphRightBinaryPrefix31 S V).deg = V.deg+(0-1) := by
  let a : Table.Walk (G) (.inr (K₀)) (.inl ()) :=
    Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val
      (Table.Walk.nil (L:=(G)) (Sum.inr (K₀)))
  change (V.append a).deg = V.deg+(0-1)
  exact (deg_append V a).trans
    (congrArg (fun d : ℤ => V.deg+d) (show a.deg=0-1 from rfl))

theorem originalResidueGraph_rightProduct_sameMixed31 {X Y : S.supported.Obj}
    (b : (S.supported.dg.hom X (K₀)).X q) (c : (S.supported.dg.hom Y X).X p) :
    (G).m (a:=.inr Y) (b:=.inr X) (c:=.inr (K₀)) (rfl : q+p=q+p) b c =
      (G).m (a:=.inr Y) (b:=.inr X) (c:=.inl ()) (rfl : q+p=q+p) b c :=
  (originalResidueGraph_sourceAction31 S (X:=Y) (Y:=X)
    (i:=q) (j:=p) (n:=q+p) rfl b c).symm

theorem originalResidueGraph_seam_right_suffix_binary31 {X Y Z : S.supported.Obj}
    (f : TermsAt (G) r) (V : Table.Walk (G) (.inl ()) (.inl ()))
    (b : (S.supported.dg.hom X (K₀)).X q) (c : (S.supported.dg.hom Y X).X p)
    (W : Table.Walk (G) (.inr Z) (.inr Y))
    (h : V.deg+(q-1+(p-1+W.deg))+(r-1)+1=n) :
    following f (originalResidueGraphRightBinaryPrefix31 S V)
      (show ((G).hom (.inr X) (.inr (K₀))).X q from b)
      (.cons (show ((G).hom (.inr Y) (.inr X)).X p from c) W)
      (show (originalResidueGraphRightBinaryPrefix31 S V).deg+
        (q-1+(p-1+W.deg))+r+1=n by
          rw [originalResidueGraphRightBinaryPrefix_deg31 S V]
          omega) =
      twist (V.deg+r-1+(q-1))
        (Slot f (originalResidueGraphRightBinaryPrefix31 S V) W (p:=q+p)
          (show (originalResidueGraphRightBinaryPrefix31 S V).deg+
            ((q+p)-1+W.deg)+r=n by
              rw [originalResidueGraphRightBinaryPrefix_deg31 S V]
              omega)
          (show ((G).hom (.inr Y) (.inr (K₀))).X (q+p) from
            (G).m (a:=.inr Y) (b:=.inr X) (c:=.inl ()) rfl b c)) := by
  have hs : (originalResidueGraphRightBinaryPrefix31 S V).deg+r+(q-1) =
      V.deg+r-1+(q-1) := by
    rw [originalResidueGraphRightBinaryPrefix_deg31 S V]
    omega
  rw [following_cons]
  unfold collapse
  rw [hs]
  exact congrArg (twist (V.deg+r-1+(q-1))) (slot_congr f
    (originalResidueGraphRightBinaryPrefix31 S V) W
    (originalResidueGraph_rightProduct_sameMixed31 S b c))

#print axioms originalResidueGraph_rightProduct_sameMixed31
#print axioms originalResidueGraph_seam_right_suffix_binary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
