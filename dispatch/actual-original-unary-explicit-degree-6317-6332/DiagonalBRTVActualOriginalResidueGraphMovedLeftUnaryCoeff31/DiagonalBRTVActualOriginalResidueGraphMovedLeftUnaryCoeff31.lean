import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphMovedLeftAnchorSlot31
import HigherReconstruction.DiagonalWalkRecursion

/-! Off-seam unary coefficient read for an original left letter
situated after the selected anchor. First differentiating that
letter on the left and then reading the anchor gives exactly
the same original cochain coefficient as differentiating its
actual moved right letter at the selected slot. -/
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

theorem originalResidueGraphMovedLeftUnary_coeff31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) (Q : Table.Walk (LC) () ())
    (a : ((LC).hom () ()).X p) (V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀))
    (h : (originalResidueGraphMovedLeftSlotPrefix31 S P Q).deg+
      (p-1+(originalResidueGraphAnchorRightRemainder31 S V U).deg)+r+1=n) :
    let B := originalResidueGraphMovedLeftSlotPrefix31 S P Q
    let T := originalResidueGraphAnchorRightRemainder31 S V U
    let da := ((LC).hom () ()).d p a
    let Wd := originalResidueGraphLeftAnchorWord31 S (Q.append (Table.Walk.cons (p:=p+1) da V)) P U
    let hD : B.deg+((p+1)-1+T.deg)+r=n :=
      (show B.deg+((p+1)-1+T.deg)+r = B.deg+(p-1+T.deg)+r+1 by ring).trans
        (show B.deg+(p-1+T.deg)+r+1=n from h)
    let eW : Wd=B.append (Table.Walk.cons (p:=p+1) (originalResidueGraphMovedLeftLetter31 S da) T) :=
      originalResidueGraphAnchorWord_movedLeftSlot31 S P Q da V U
    let hW : Wd.deg+r=n := by rw [eW,deg_append,deg_cons,hD]
    Slot f B T (p:=p+1) hD
      (((G).hom (.inr (K₀)) (.inr (K₀))).d p (originalResidueGraphMovedLeftLetter31 S a)) =
        f Wd hW := by
  intro B T da Wd hD eW hW
  have hT : (B.append (Table.Walk.cons (p:=p+1) (originalResidueGraphMovedLeftLetter31 S da) T)).deg+r=n := by
    rw [deg_append,deg_cons,hD]
  calc
    _ = Slot f B T (p:=p+1) hD (originalResidueGraphMovedLeftLetter31 S da) :=
      slot_congr f B T (originalResidueGraphMovedLeftLetter_d31 S a)
    _ = _ := term_congr f (ea:=hT) (eb:=hW) eW.symm

#print axioms originalResidueGraphMovedLeftUnary_coeff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
