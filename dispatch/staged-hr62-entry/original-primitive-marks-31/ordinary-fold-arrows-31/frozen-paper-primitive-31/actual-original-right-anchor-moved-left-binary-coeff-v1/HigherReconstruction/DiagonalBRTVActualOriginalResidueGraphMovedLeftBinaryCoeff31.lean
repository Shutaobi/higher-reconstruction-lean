import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphMovedLeftBinaryWord31
import HigherReconstruction.DiagonalWalkRecursion

/-! One exact native off-seam binary coefficient after two
original left letters have both moved to the right leg.
The merge takes place in their original left word; the anchor,
cochain, untouched suffix, sign and output degree are fixed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {Y : S.supported.Obj} {p q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S
local notation "LC" => Table.single (S.supported.dg.atLabel (K₀))
local notation "J" => Table.Graph.right (F)
local notation "D" => S.supported.dg

theorem originalResidueGraphMovedLeftBinaryFollowing_coeff31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) (Q : Table.Walk (LC) () ())
    (a : ((LC).hom () ()).X p) (b : ((LC).hom () ()).X q)
    (V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀))
    (h : (originalResidueGraphMovedLeftSlotPrefix31 S P Q).deg+
      (p-1+(q-1+(originalResidueGraphAnchorRightRemainder31 S V U).deg))+r+1=n) :
    let B := originalResidueGraphMovedLeftSlotPrefix31 S P Q
    let T := originalResidueGraphAnchorRightRemainder31 S V U
    let c := originalResidueGraphBeforeSeamLeftProduct31 S a b
    let Wd := originalResidueGraphLeftAnchorWord31 S
      (Q.append (Table.Walk.cons (L:=(LC)) (x:=()) (y:=()) (z:=()) (p:=p+q) c V)) P U
    let hD : B.deg+((p+q)-1+T.deg)+r=n :=
      (show B.deg+((p+q)-1+T.deg)+r = B.deg+(p-1+(q-1+T.deg))+r+1 by ring).trans
        (show B.deg+(p-1+(q-1+T.deg))+r+1=n from h)
    let eW : Wd=B.append (Table.Walk.cons (p:=p+q) (originalResidueGraphMovedLeftLetter31 S c) T) :=
      originalResidueGraphAnchorWord_movedLeftSlot31 S P Q c V U
    let hW : Wd.deg+r=n := by rw [eW,deg_append,deg_cons,hD]
    following (L:=(G)) (p:=p) (n:=n) f B (originalResidueGraphMovedLeftLetter31 S a)
      (Table.Walk.cons (p:=q) (originalResidueGraphMovedLeftLetter31 S b) T)
      (show B.deg+(p-1+(q-1+T.deg))+r+1=n from h) =
        twist (B.deg+r+(p-1)) (f Wd hW) := by
  intro B T c Wd hD eW hW
  let a₀ := originalResidueGraphMovedLeftLetter31 S a
  let b₀ := originalResidueGraphMovedLeftLetter31 S b
  let m₀ : ((G).hom (.inr (K₀)) (.inr (K₀))).X (p+q) :=
    (G).m (a:=.inr (K₀)) (b:=.inr (K₀)) (c:=.inr (K₀)) (i:=p) (j:=q) (n:=p+q) rfl a₀ b₀
  have eM : m₀ = originalResidueGraphMovedLeftLetter31 S c :=
    originalResidueGraphMovedLeftProduct_push31 S a b
  have hT : (B.append (Table.Walk.cons (p:=p+q) (originalResidueGraphMovedLeftLetter31 S c) T)).deg+r=n := by
    rw [deg_append,deg_cons,hD]
  calc
    _ = twist (B.deg+r+(p-1)) (Slot f B T (p:=p+q) hD m₀) := rfl
    _ = twist (B.deg+r+(p-1)) (Slot f B T (p:=p+q) hD (originalResidueGraphMovedLeftLetter31 S c)) :=
      congrArg (twist (B.deg+r+(p-1))) (slot_congr f B T eM)
    _ = _ := congrArg (twist (B.deg+r+(p-1))) (term_congr f (ea:=hT) (eb:=hW) eW.symm)

#print axioms originalResidueGraphMovedLeftBinaryFollowing_coeff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
