import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorWord31

/-! A selected original left letter that stays strictly before
the chosen seam. Its prefix changes degree when the letter is
differentiated, but the original left label, ordinal, and native
right remainder do not change. -/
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

def originalResidueGraphStayedLeftLetter31 (a : ((LC).hom () ()).X p) :
    ((G).hom (.inl ()) (.inl ())).X p :=
  (I).push () () p a

theorem originalResidueGraphStayedLeftLetter_d31 (a : ((LC).hom () ()).X p) :
    ((G).hom (.inl ()) (.inl ())).d p (originalResidueGraphStayedLeftLetter31 S a) =
      originalResidueGraphStayedLeftLetter31 S (((LC).hom () ()).d p a) := rfl

def originalResidueGraphBeforeSeamPrefix31
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (Q : Table.Walk (LC) () ()) : Table.Walk (G) (.inl ()) (.inl ()) :=
  P.append ((Table.Walk.cons (L:=(LC)) (x:=()) (y:=()) (z:=()) (p:=p) a Q).map (I))

theorem originalResidueGraphBeforeSeamPrefix_d_deg31
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (Q : Table.Walk (LC) () ()) :
    (originalResidueGraphBeforeSeamPrefix31 S P (((LC).hom () ()).d p a) Q).deg =
      (originalResidueGraphBeforeSeamPrefix31 S P a Q).deg+1 := by
  simp only [originalResidueGraphBeforeSeamPrefix31,deg_append,deg_map,deg_cons]
  omega

theorem originalResidueGraphBeforeSeamPrefix_d_length31
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (Q : Table.Walk (LC) () ()) :
    nativeHochWalkLength31 (originalResidueGraphBeforeSeamPrefix31 S P (((LC).hom () ()).d p a) Q) =
      nativeHochWalkLength31 (originalResidueGraphBeforeSeamPrefix31 S P a Q) := by
  simp only [originalResidueGraphBeforeSeamPrefix31,nativeHochWalkLength_append31,
    nativeHochWalkLength_map31,nativeHochWalkLength_cons31]

theorem originalResidueGraphAnchorWord_beforeSeamSlot31
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (Q V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀)) :
    originalResidueGraphLeftAnchorWord31 S V (originalResidueGraphBeforeSeamPrefix31 S P a Q) U =
      P.append (Table.Walk.cons (p:=p) (originalResidueGraphStayedLeftLetter31 S a)
        (originalResidueGraphLeftAnchorWord31 S V (Q.map (I)) U)) := by
  let A := (Table.Walk.cons (L:=(LC)) (x:=()) (y:=()) (z:=()) (p:=p) a Q).map (I)
  let T := Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val (((V.map (F)).append U).map (J))
  change (P.append A).append T = P.append (A.append T)
  exact Table.Walk.rec (motive:=fun _ w =>
      (w.append A).append T = w.append (A.append T))
    rfl (fun c _ ih => congrArg (fun w => Table.Walk.cons c w) ih) P

#print axioms originalResidueGraphStayedLeftLetter_d31
#print axioms originalResidueGraphBeforeSeamPrefix_d_deg31
#print axioms originalResidueGraphBeforeSeamPrefix_d_length31
#print axioms originalResidueGraphAnchorWord_beforeSeamSlot31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
