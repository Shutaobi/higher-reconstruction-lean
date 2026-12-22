import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphBeforeSeamBinaryCoeff31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorRows31

/-! Fixed actual merged anchor after one before-seam binary
following face. It is the same original f coefficient on
both the native following read and the chosen merged anchor
row, in one homogeneous output fiber. -/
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

def originalResidueGraphBeforeSeamBinaryMergedPrefix31
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (b : ((LC).hom () ()).X q) (Q : Table.Walk (LC) () ()) :
    Table.Walk (G) (.inl ()) (.inl ()) :=
  originalResidueGraphBeforeSeamPrefix31 S P (originalResidueGraphBeforeSeamLeftProduct31 S a b) Q

theorem originalResidueGraphBeforeSeamBinaryMergedRow_grade31
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (b : ((LC).hom () ()).X q) (Q V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀))
    (h : P.deg+(p-1+(q-1+(originalResidueGraphLeftAnchorWord31 S V (Q.map (I)) U).deg))+r+1=n) :
    (originalResidueGraphBeforeSeamBinaryMergedPrefix31 S P a b Q).deg+V.deg+U.deg+(r-1)=n := by
  let K := originalResidueGraphBeforeSeamBinaryMergedPrefix31 S P a b Q
  let T := originalResidueGraphLeftAnchorWord31 S V (Q.map (I)) U
  let W := originalResidueGraphLeftAnchorWord31 S V K U
  let c := originalResidueGraphBeforeSeamLeftProduct31 S a b
  have eW : W=P.append (Table.Walk.cons (p:=p+q) (originalResidueGraphStayedLeftLetter31 S c) T) :=
    originalResidueGraphAnchorWord_beforeSeamSlot31 S P c Q V U
  have hD : P.deg+((p+q)-1+T.deg)+r=n :=
    (show P.deg+((p+q)-1+T.deg)+r = P.deg+(p-1+(q-1+T.deg))+r+1 by ring).trans
      (show P.deg+(p-1+(q-1+T.deg))+r+1=n from h)
  have hW : W.deg+r=n := by rw [eW,deg_append,deg_cons,hD]
  have eDeg : W.deg=K.deg+V.deg+U.deg-1 := originalResidueGraphLeftAnchorWord_deg31 S V K U
  exact ((show K.deg+V.deg+U.deg+(r-1)=K.deg+V.deg+U.deg-1+r by ring).trans
    (congrArg (·+r) eDeg).symm).trans hW

def originalResidueGraphBeforeSeamBinaryMergedAnchorCoeff31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (b : ((LC).hom () ()).X q) (Q V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀))
    (h : P.deg+(p-1+(q-1+(originalResidueGraphLeftAnchorWord31 S V (Q.map (I)) U).deg))+r+1=n) :
    ((G).hom (.inr Y) (.inl ())).X n :=
  let K := originalResidueGraphBeforeSeamBinaryMergedPrefix31 S P a b Q
  f (originalResidueGraphLeftAnchorWord31 S V K U) (by
    rw [originalResidueGraphLeftAnchorWord_deg31]
    exact (show K.deg+V.deg+U.deg-1+r=K.deg+V.deg+U.deg+(r-1) by ring).trans
      (originalResidueGraphBeforeSeamBinaryMergedRow_grade31 S P a b Q V U h))

theorem originalResidueGraphBeforeSeamBinaryFollowing_mergedAnchor31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (b : ((LC).hom () ()).X q) (Q V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀))
    (h : P.deg+(p-1+(q-1+(originalResidueGraphLeftAnchorWord31 S V (Q.map (I)) U).deg))+r+1=n) :
    following (L:=(G)) (p:=p) (n:=n) f P (originalResidueGraphStayedLeftLetter31 S a)
      (Table.Walk.cons (p:=q) (originalResidueGraphStayedLeftLetter31 S b)
        (originalResidueGraphLeftAnchorWord31 S V (Q.map (I)) U)) h =
      twist (P.deg+r+(p-1)) (originalResidueGraphBeforeSeamBinaryMergedAnchorCoeff31 S f P a b Q V U h) :=
  originalResidueGraphBeforeSeamBinaryFollowing_coeff31 S f P a b Q V U h

theorem originalResidueGraphBeforeSeamBinaryMergedRow_read31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (b : ((LC).hom () ()).X q) (Q V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀))
    (h : P.deg+(p-1+(q-1+(originalResidueGraphLeftAnchorWord31 S V (Q.map (I)) U).deg))+r+1=n) :
    let K := originalResidueGraphBeforeSeamBinaryMergedPrefix31 S P a b Q
    originalResidueGraphLeftAnchorRow31 S f V K U
      (originalResidueGraphBeforeSeamBinaryMergedRow_grade31 S P a b Q V U h) =
      twist (K.deg+r-1) (originalResidueGraphBeforeSeamBinaryMergedAnchorCoeff31 S f P a b Q V U h) := rfl

#print axioms originalResidueGraphBeforeSeamBinaryMergedRow_grade31
#print axioms originalResidueGraphBeforeSeamBinaryFollowing_mergedAnchor31
#print axioms originalResidueGraphBeforeSeamBinaryMergedRow_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
