import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphMovedLeftAnchorSlot31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphBeforeSeamBinaryWord31

/-! Two consecutive original left letters strictly after a chosen
seam. They are both moved by the same original singleton functor
and its right inclusion. Their product and their split anchored
word use those very maps and keep the same untouched remainder. -/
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

theorem originalResidueGraphMovedLeftProduct_push31
    (a : ((LC).hom () ()).X p) (b : ((LC).hom () ()).X q) :
    (G).m (a:=.inr (K₀)) (b:=.inr (K₀)) (c:=.inr (K₀)) (i:=p) (j:=q) (n:=p+q) rfl
      (originalResidueGraphMovedLeftLetter31 S a) (originalResidueGraphMovedLeftLetter31 S b) =
        originalResidueGraphMovedLeftLetter31 S (originalResidueGraphBeforeSeamLeftProduct31 S a b) := rfl

theorem originalResidueGraphMovedLeftSlotPrefix_deg31
    (P : Table.Walk (G) (.inl ()) (.inl ())) (Q : Table.Walk (LC) () ()) :
    (originalResidueGraphMovedLeftSlotPrefix31 S P Q).deg=P.deg+Q.deg-1 := by
  rw [originalResidueGraphMovedLeftSlotPrefix31,deg_append,deg_cons,deg_map,deg_map]
  ring

theorem originalResidueGraphAnchorWord_movedLeftPair31
    (P : Table.Walk (G) (.inl ()) (.inl ())) (Q : Table.Walk (LC) () ())
    (a : ((LC).hom () ()).X p) (b : ((LC).hom () ()).X q)
    (V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀)) :
    originalResidueGraphLeftAnchorWord31 S
      (Q.append (Table.Walk.cons (L:=(LC)) (x:=()) (y:=()) (z:=()) (p:=p) a
        (Table.Walk.cons (L:=(LC)) (x:=()) (y:=()) (z:=()) (p:=q) b V))) P U =
      (originalResidueGraphMovedLeftSlotPrefix31 S P Q).append
        (Table.Walk.cons (p:=p) (originalResidueGraphMovedLeftLetter31 S a)
          (Table.Walk.cons (p:=q) (originalResidueGraphMovedLeftLetter31 S b)
            (originalResidueGraphAnchorRightRemainder31 S V U))) := by
  let Vb := Table.Walk.cons (L:=(LC)) (x:=()) (y:=()) (z:=()) (p:=q) b V
  have eb : originalResidueGraphAnchorRightRemainder31 S Vb U =
      Table.Walk.cons (p:=q) (originalResidueGraphMovedLeftLetter31 S b)
        (originalResidueGraphAnchorRightRemainder31 S V U) := rfl
  exact (originalResidueGraphAnchorWord_movedLeftSlot31 S P Q a Vb U).trans
    (congrArg (fun T : Table.Walk (G) (.inr Y) (.inr (K₀)) =>
      (originalResidueGraphMovedLeftSlotPrefix31 S P Q).append
        (Table.Walk.cons (p:=p) (originalResidueGraphMovedLeftLetter31 S a) T)) eb)

#print axioms originalResidueGraphMovedLeftProduct_push31
#print axioms originalResidueGraphMovedLeftSlotPrefix_deg31
#print axioms originalResidueGraphAnchorWord_movedLeftPair31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
