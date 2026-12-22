import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorWord31

/-! Actual earlier and next anchor words on the same original
left letter, with exactly the same native right remainder. -/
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

private theorem originalResidueGraphAppendSingleAnchor31
    {X A B C : Unit ⊕ S.supported.Obj} (P : Table.Walk (G) B C)
    (a : ((G).hom A B).X p) (W : Table.Walk (G) X A) :
    (P.append (Table.Walk.cons (p:=p) a (Table.Walk.nil (L:=(G)) A))).append W =
      P.append (Table.Walk.cons (p:=p) a W) := by
  induction P with
  | nil => rfl
  | cons b P ih => exact congrArg (fun v => Table.Walk.cons b v) ih

def originalResidueGraphAnchorRightRemainder31
    (V : Table.Walk (LC) () ()) (U : Table.Walk S.supported.dg Y (K₀)) :
    Table.Walk (G) (.inr Y) (.inr (K₀)) :=
  ((V.map (F)).append U).map (J)

theorem originalResidueGraphLeftAnchorEarlierWord31
    (P : Table.Walk (G) (.inl ()) (.inl ()))
    (a : (S.supported.dg.hom (K₀) (K₀)).X p)
    (V : Table.Walk (LC) () ()) (U : Table.Walk S.supported.dg Y (K₀)) :
    originalResidueGraphLeftAnchorWord31 S (Table.Walk.cons (p:=p) a V) P U =
      P.append (Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val
        (Table.Walk.cons (p:=p) (show ((G).hom (.inr (K₀)) (.inr (K₀))).X p from a)
          (originalResidueGraphAnchorRightRemainder31 S V U))) :=
  originalResidueGraphLeftAnchorWord_cons_first31 S a V P U

theorem originalResidueGraphLeftAnchorLaterWord31
    (P : Table.Walk (G) (.inl ()) (.inl ()))
    (a : (S.supported.dg.hom (K₀) (K₀)).X p)
    (V : Table.Walk (LC) () ()) (U : Table.Walk S.supported.dg Y (K₀)) :
    originalResidueGraphLeftAnchorWord31 S V
        (originalResidueGraphAdvanceLeftAnchor31 S P (s:=()) (t:=()) a) U =
      P.append (Table.Walk.cons (p:=p) (show ((G).hom (.inl ()) (.inl ())).X p from a)
        (Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val
          (originalResidueGraphAnchorRightRemainder31 S V U))) := by
  let b : ((G).hom (.inl ()) (.inl ())).X p := a
  let T : Table.Walk (G) (.inr Y) (.inl ()) :=
    Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val
      (originalResidueGraphAnchorRightRemainder31 S V U)
  change (P.append (Table.Walk.cons (p:=p) b
    (Table.Walk.nil (L:=(G)) (Sum.inl ())))).append T =
      P.append (Table.Walk.cons (p:=p) b T)
  exact originalResidueGraphAppendSingleAnchor31 S (X:=.inr Y)
    (A:=.inl ()) (B:=.inl ()) (C:=.inl ()) (p:=p) P b T

#print axioms originalResidueGraphLeftAnchorEarlierWord31
#print axioms originalResidueGraphLeftAnchorLaterWord31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
