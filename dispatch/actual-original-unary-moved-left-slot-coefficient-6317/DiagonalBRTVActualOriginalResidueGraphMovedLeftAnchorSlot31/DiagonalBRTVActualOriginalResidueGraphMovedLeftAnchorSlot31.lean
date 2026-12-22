import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorNeighbors31

/-! One fixed original left letter lying strictly after a selected
seam. When that letter is moved to the native right tail it
uses the actual singleton embedding and the actual right
inclusion, and the same two flanking native words are retained. -/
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

def originalResidueGraphMovedLeftLetter31 (a : ((LC).hom () ()).X p) :
    ((G).hom (.inr (K₀)) (.inr (K₀))).X p :=
  (J).push ((F).obj ()) ((F).obj ()) p ((F).push () () p a)

theorem originalResidueGraphMovedLeftLetter_d31 (a : ((LC).hom () ()).X p) :
    ((G).hom (.inr (K₀)) (.inr (K₀))).d p (originalResidueGraphMovedLeftLetter31 S a) =
      originalResidueGraphMovedLeftLetter31 S (((LC).hom () ()).d p a) := rfl

def originalResidueGraphMovedLeftSlotPrefix31
    (P : Table.Walk (G) (.inl ()) (.inl ())) (Q : Table.Walk (LC) () ()) :
    Table.Walk (G) (.inr (K₀)) (.inl ()) :=
  P.append (Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val ((Q.map (F)).map (J)))

private theorem originalResidueGraphMovedLeftRemainder_split31 {t₀ : Unit}
    (Q : Table.Walk (LC) () t₀) (a : ((LC).hom () ()).X p)
    (V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀)) :
    ((((Q.append (Table.Walk.cons (p:=p) a V)).map (F)).append U).map (J)) =
      ((Q.map (F)).map (J)).append (Table.Walk.cons (p:=p) (originalResidueGraphMovedLeftLetter31 S a)
        (originalResidueGraphAnchorRightRemainder31 S V U)) := by
  induction Q with
  | nil => rfl
  | cons c Q ih =>
    exact congrArg (fun w : Table.Walk (G) (.inr Y) (.inr (K₀)) =>
      Table.Walk.cons (L:=(G)) (z:=.inr (K₀)) (originalResidueGraphMovedLeftLetter31 S c) w) ih

theorem originalResidueGraphAnchorWord_movedLeftSlot31
    (P : Table.Walk (G) (.inl ()) (.inl ())) (Q : Table.Walk (LC) () ())
    (a : ((LC).hom () ()).X p) (V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀)) :
    originalResidueGraphLeftAnchorWord31 S (Q.append (Table.Walk.cons (p:=p) a V)) P U =
      (originalResidueGraphMovedLeftSlotPrefix31 S P Q).append
        (Table.Walk.cons (p:=p) (originalResidueGraphMovedLeftLetter31 S a)
          (originalResidueGraphAnchorRightRemainder31 S V U)) := by
  let Q₀ := (Q.map (F)).map (J)
  let T := Table.Walk.cons (p:=p) (originalResidueGraphMovedLeftLetter31 S a)
    (originalResidueGraphAnchorRightRemainder31 S V U)
  have h₁ : originalResidueGraphLeftAnchorWord31 S (Q.append (Table.Walk.cons (p:=p) a V)) P U =
      P.append (Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val (Q₀.append T)) :=
    congrArg (fun w : Table.Walk (G) (.inr Y) (.inr (K₀)) =>
      P.append (Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val w))
        (originalResidueGraphMovedLeftRemainder_split31 S Q a V U)
  have h₂ : (originalResidueGraphMovedLeftSlotPrefix31 S P Q).append T =
      P.append (Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val (Q₀.append T)) :=
    Table.Walk.rec (motive:=fun _ w =>
        (w.append (Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val Q₀)).append T =
          w.append (Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val (Q₀.append T)))
      rfl (fun c _ ih => congrArg (fun w => Table.Walk.cons c w) ih) P
  exact h₁.trans h₂.symm

#print axioms originalResidueGraphMovedLeftLetter_d31
#print axioms originalResidueGraphAnchorWord_movedLeftSlot31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
