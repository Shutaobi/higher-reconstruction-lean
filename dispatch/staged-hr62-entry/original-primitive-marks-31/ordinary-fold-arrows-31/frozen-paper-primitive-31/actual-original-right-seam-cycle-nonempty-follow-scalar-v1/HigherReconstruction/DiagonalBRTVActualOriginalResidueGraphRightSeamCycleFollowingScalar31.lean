import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixBinaryProduct31
import HigherReconstruction.DiagonalWalkFollowingFaceSignedPrefix31
import HigherReconstruction.DiagonalWalkActualCycles31

/-! The scalar of the original nonempty following face, read on the
same graph cocycle. Its chosen native consecutive right arrows are
multiplied in the native right table, and only that product is
pushed into the graph. There is no comparison to another cochain. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u v w
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

private theorem originalResidueGraphFollowing_tail_congr31
    {I : Type w} {L : Table.{u,v,w} k I} {x y z d : I} {p r n : ℤ}
    (f : TermsAt L r) (V : Table.Walk L y z) (a : (L.hom d y).X p)
    {U W : Table.Walk L x d} {hu : V.deg+(p-1+U.deg)+r+1=n} {hw : V.deg+(p-1+W.deg)+r+1=n}
    (e : U=W) : following f V a U hu = following f V a W hw := by
  subst W
  rfl

theorem originalResidueGraphRightSeam_cycleFollowingDegree31 {B X Y : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) (hi : i.val+1<nativeHochWalkLength31 U) (r : ℤ) :
    let a := nativeHochWalkSlotAt31 U i
    let c := NativeHochWalkSlot31.followingHead31 a hi
    let A := originalResidueGraphInsertedRightPrefix31 S V b P
    let B := originalResidueGraphOffAnchorSuffixSlot31 S A U i
    let C := originalResidueGraphOffAnchorSuffixFollowing31 S A U i hi
    B.headWord.deg+(B.degree-1+B.tailWord.deg)+r+1 =
      B.headWord.deg+((a.degree+c.degree)-1+C.tailWord.deg)+r := by
  intro a c A B C
  have hC : B.tailWord.deg=C.degree-1+C.tailWord.deg :=
    following_cons_degree31 C.letter C.tailWord C.readsWord
  have hp : B.degree=a.degree := rfl
  have hq : C.degree=c.degree := rfl
  omega

theorem originalResidueGraphRightSeam_cycleFollowingScalar31 {B X Y : S.supported.Obj}
    (ζ : Table.Walk.Cycle (G) r)
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) (hi : i.val+1<nativeHochWalkLength31 U) :
    let a := nativeHochWalkSlotAt31 U i
    let c := NativeHochWalkSlot31.followingHead31 a hi
    let A := originalResidueGraphInsertedRightPrefix31 S V b P
    let B := originalResidueGraphOffAnchorSuffixSlot31 S A U i
    let C := originalResidueGraphOffAnchorSuffixFollowing31 S A U i hi
    ∀ h : B.headWord.deg+(B.degree-1+B.tailWord.deg)+r+1=n,
      following (p:=B.degree) (n:=n) ζ.terms B.headWord B.letter B.tailWord h =
        twist (B.headWord.deg+r+(a.degree-1))
          (Slot ζ.terms B.headWord C.tailWord (p:=a.degree+c.degree) (n:=n)
            ((originalResidueGraphRightSeam_cycleFollowingDegree31 S V b P U i hi r).symm.trans h)
            ((Table.Graph.right (F)).push c.middle a.targetLabel (a.degree+c.degree)
              (S.supported.dg.m (a:=c.middle) (b:=a.sourceLabel) (c:=a.targetLabel)
                rfl a.letter c.letter))) := by
  intro a c A B C h
  have hC : B.tailWord.deg=C.degree-1+C.tailWord.deg :=
    following_cons_degree31 C.letter C.tailWord C.readsWord
  have hc : B.headWord.deg+(B.degree-1+(C.degree-1+C.tailWord.deg))+r+1=n :=
    (congrArg (fun u : ℤ => B.headWord.deg+(B.degree-1+u)+r+1) hC).symm.trans h
  have hm : (G).m (a:=C.middle) (b:=B.sourceLabel) (c:=B.targetLabel)
      (rfl : B.degree+C.degree=B.degree+C.degree) B.letter C.letter =
      (Table.Graph.right (F)).push c.middle a.targetLabel (a.degree+c.degree)
        (S.supported.dg.m (a:=c.middle) (b:=a.sourceLabel) (c:=a.targetLabel)
          rfl a.letter c.letter) :=
    originalResidueGraphOffAnchor_rightLetters_product31 S A U i hi
  calc
    _ = following ζ.terms B.headWord B.letter (.cons C.letter C.tailWord) hc :=
      originalResidueGraphFollowing_tail_congr31 S ζ.terms B.headWord B.letter C.readsWord.symm
    _ = collapse ζ.terms B.headWord B.letter C.letter C.tailWord hc :=
      following_cons ζ.terms B.headWord B.letter C.letter C.tailWord hc
    _ = _ := congrArg (twist (B.headWord.deg+r+(a.degree-1)))
      (slot_congr ζ.terms B.headWord C.tailWord hm)

#print axioms originalResidueGraphRightSeam_cycleFollowingDegree31
#print axioms originalResidueGraphRightSeam_cycleFollowingScalar31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
