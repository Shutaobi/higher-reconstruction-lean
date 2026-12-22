import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphBeforeSeamBinaryWord31
import HigherReconstruction.DiagonalWalkRecursion

/-! One actual off-seam binary following face in the retained
left prefix. It evaluates the same f on the same anchored
word with only this adjacent original left pair merged.
The suspended face sign and native output degree are unchanged. -/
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

theorem originalResidueGraphBeforeSeamBinaryFollowing_coeff31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (b : ((LC).hom () ()).X q) (Q V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀))
    (h : P.deg+(p-1+(q-1+(originalResidueGraphLeftAnchorWord31 S V (Q.map (I)) U).deg))+r+1=n) :
    let T := originalResidueGraphLeftAnchorWord31 S V (Q.map (I)) U
    let c := originalResidueGraphBeforeSeamLeftProduct31 S a b
    let Wd := originalResidueGraphLeftAnchorWord31 S V (originalResidueGraphBeforeSeamPrefix31 S P c Q) U
    let hD : P.deg+((p+q)-1+T.deg)+r=n :=
      (show P.deg+((p+q)-1+T.deg)+r = P.deg+(p-1+(q-1+T.deg))+r+1 by ring).trans
        (show P.deg+(p-1+(q-1+T.deg))+r+1=n from h)
    let eW : Wd=P.append (Table.Walk.cons (p:=p+q) (originalResidueGraphStayedLeftLetter31 S c) T) :=
      originalResidueGraphAnchorWord_beforeSeamSlot31 S P c Q V U
    let hW : Wd.deg+r=n := by rw [eW,deg_append,deg_cons,hD]
    following (L:=(G)) (p:=p) (n:=n) f P (originalResidueGraphStayedLeftLetter31 S a)
      (Table.Walk.cons (p:=q) (originalResidueGraphStayedLeftLetter31 S b) T)
      (show P.deg+(p-1+(q-1+T.deg))+r+1=n from h) =
        twist (P.deg+r+(p-1)) (f Wd hW) := by
  intro T c Wd hD eW hW
  let a₀ := originalResidueGraphStayedLeftLetter31 S a
  let b₀ := originalResidueGraphStayedLeftLetter31 S b
  let m₀ : ((G).hom (.inl ()) (.inl ())).X (p+q) :=
    (G).m (a:=.inl ()) (b:=.inl ()) (c:=.inl ()) (p:=p) (q:=q) (n:=p+q) rfl a₀ b₀
  have eM : m₀ = originalResidueGraphStayedLeftLetter31 S c :=
    originalResidueGraphBeforeSeamLeftProduct_push31 S a b
  have hT : (P.append (Table.Walk.cons (p:=p+q) (originalResidueGraphStayedLeftLetter31 S c) T)).deg+r=n := by
    rw [deg_append,deg_cons,hD]
  calc
    _ = twist (P.deg+r+(p-1)) (Slot f P T (p:=p+q) hD m₀) := rfl
    _ = twist (P.deg+r+(p-1)) (Slot f P T (p:=p+q) hD (originalResidueGraphStayedLeftLetter31 S c)) :=
      congrArg (twist (P.deg+r+(p-1))) (slot_congr f P T eM)
    _ = _ := congrArg (twist (P.deg+r+(p-1))) (term_congr f (ea:=hT) (eb:=hW) eW.symm)

#print axioms originalResidueGraphBeforeSeamBinaryFollowing_coeff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
