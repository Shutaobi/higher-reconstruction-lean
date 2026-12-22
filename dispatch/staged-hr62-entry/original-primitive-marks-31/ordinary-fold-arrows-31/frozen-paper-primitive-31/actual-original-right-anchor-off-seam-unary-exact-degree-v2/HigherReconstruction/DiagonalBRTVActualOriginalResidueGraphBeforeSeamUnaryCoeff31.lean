import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphBeforeSeamUnaryWord31
import HigherReconstruction.DiagonalWalkRecursion

/-! The actual unary coefficient of an original left letter before
the seam. It is the original cochain at the same anchor with
this letter differentiated in the retained left prefix. The
native tail (including the seam and right remainder) is fixed. -/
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

theorem originalResidueGraphBeforeSeamUnary_coeff31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (Q V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀))
    (h : P.deg+(p-1+(originalResidueGraphLeftAnchorWord31 S V (Q.map (I)) U).deg)+r+1=n) :
    let T := originalResidueGraphLeftAnchorWord31 S V (Q.map (I)) U
    let da := ((LC).hom () ()).d p a
    let Wd := originalResidueGraphLeftAnchorWord31 S V (originalResidueGraphBeforeSeamPrefix31 S P da Q) U
    let hD : P.deg+((p+1)-1+T.deg)+r=n :=
      (show P.deg+((p+1)-1+T.deg)+r = P.deg+(p-1+T.deg)+r+1 by ring).trans
        (show P.deg+(p-1+T.deg)+r+1=n from h)
    let eW : Wd=P.append (Table.Walk.cons (p:=p+1) (originalResidueGraphStayedLeftLetter31 S da) T) :=
      originalResidueGraphAnchorWord_beforeSeamSlot31 S P da Q V U
    let hW : Wd.deg+r=n := by rw [eW,deg_append,deg_cons,hD]
    Slot f P T (p:=p+1) hD
      (((G).hom (.inl ()) (.inl ())).d p (originalResidueGraphStayedLeftLetter31 S a)) =
        f Wd hW := by
  intro T da Wd hD eW hW
  have hT : (P.append (Table.Walk.cons (p:=p+1) (originalResidueGraphStayedLeftLetter31 S da) T)).deg+r=n := by
    rw [deg_append,deg_cons,hD]
  calc
    _ = Slot f P T (p:=p+1) hD (originalResidueGraphStayedLeftLetter31 S da) :=
      slot_congr f P T (originalResidueGraphStayedLeftLetter_d31 S a)
    _ = _ := term_congr f (ea:=hT) (eb:=hW) eW.symm

#print axioms originalResidueGraphBeforeSeamUnary_coeff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
