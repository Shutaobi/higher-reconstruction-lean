import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphBeforeSeamUnaryWord31

/-! The two selected off-seam letters both stay in the actual
left leg. Their native product, merged prefix and unmerged
anchored word are read without changing the original suffix. -/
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

def originalResidueGraphBeforeSeamLeftProduct31
    (a : ((LC).hom () ()).X p) (b : ((LC).hom () ()).X q) :
    ((LC).hom () ()).X (p+q) :=
  (LC).m (a:=()) (b:=()) (c:=()) (i:=p) (j:=q) (n:=p+q) rfl a b

theorem originalResidueGraphBeforeSeamLeftProduct_push31
    (a : ((LC).hom () ()).X p) (b : ((LC).hom () ()).X q) :
    (G).m (a:=.inl ()) (b:=.inl ()) (c:=.inl ()) (i:=p) (j:=q) (n:=p+q) rfl
      (originalResidueGraphStayedLeftLetter31 S a) (originalResidueGraphStayedLeftLetter31 S b) =
        originalResidueGraphStayedLeftLetter31 S (originalResidueGraphBeforeSeamLeftProduct31 S a b) := rfl

def originalResidueGraphBeforeSeamPairPrefix31
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (b : ((LC).hom () ()).X q) (Q : Table.Walk (LC) () ()) :
    Table.Walk (G) (.inl ()) (.inl ()) :=
  P.append ((Table.Walk.cons (L:=(LC)) (x:=()) (y:=()) (z:=()) (p:=p) a
    (Table.Walk.cons (L:=(LC)) (x:=()) (y:=()) (z:=()) (p:=q) b Q)).map (I))

theorem originalResidueGraphBeforeSeamMergePrefix_deg31
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (b : ((LC).hom () ()).X q) (Q : Table.Walk (LC) () ()) :
    (originalResidueGraphBeforeSeamPrefix31 S P (originalResidueGraphBeforeSeamLeftProduct31 S a b) Q).deg =
      (originalResidueGraphBeforeSeamPairPrefix31 S P a b Q).deg+1 := by
  simp only [originalResidueGraphBeforeSeamPrefix31,originalResidueGraphBeforeSeamPairPrefix31,
    deg_append,deg_map,deg_cons]
  ring

theorem originalResidueGraphBeforeSeamMergePrefix_length31
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (b : ((LC).hom () ()).X q) (Q : Table.Walk (LC) () ()) :
    nativeHochWalkLength31 (originalResidueGraphBeforeSeamPairPrefix31 S P a b Q) =
      nativeHochWalkLength31
        (originalResidueGraphBeforeSeamPrefix31 S P (originalResidueGraphBeforeSeamLeftProduct31 S a b) Q)+1 := by
  simp only [originalResidueGraphBeforeSeamPrefix31,originalResidueGraphBeforeSeamPairPrefix31,
    nativeHochWalkLength_append31,nativeHochWalkLength_map31,nativeHochWalkLength_cons31]
  omega

theorem originalResidueGraphAnchorWord_beforeSeamPair31
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (b : ((LC).hom () ()).X q) (Q V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀)) :
    originalResidueGraphLeftAnchorWord31 S V (originalResidueGraphBeforeSeamPairPrefix31 S P a b Q) U =
      P.append (Table.Walk.cons (p:=p) (originalResidueGraphStayedLeftLetter31 S a)
        (Table.Walk.cons (p:=q) (originalResidueGraphStayedLeftLetter31 S b)
          (originalResidueGraphLeftAnchorWord31 S V (Q.map (I)) U))) := by
  let A := (Table.Walk.cons (L:=(LC)) (x:=()) (y:=()) (z:=()) (p:=p) a
    (Table.Walk.cons (L:=(LC)) (x:=()) (y:=()) (z:=()) (p:=q) b Q)).map (I)
  let T := Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val (((V.map (F)).append U).map (J))
  change (P.append A).append T = P.append (A.append T)
  exact Table.Walk.rec (motive:=fun _ w =>
      (w.append A).append T = w.append (A.append T))
    rfl (fun c _ ih => congrArg (fun w => Table.Walk.cons c w) ih) P

#print axioms originalResidueGraphBeforeSeamLeftProduct_push31
#print axioms originalResidueGraphBeforeSeamMergePrefix_deg31
#print axioms originalResidueGraphBeforeSeamMergePrefix_length31
#print axioms originalResidueGraphAnchorWord_beforeSeamPair31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
