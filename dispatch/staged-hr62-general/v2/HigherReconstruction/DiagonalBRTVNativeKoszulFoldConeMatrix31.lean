import HigherReconstruction.DiagonalBRTVNativeKoszulFoldConePair31

/-! Exact block readback of the same folded native cone. The source
operator carries its honest minus sign and the original f is the
off-diagonal entry, on the actual underlying carrier. -/

noncomputable section
open scoped DirectSum
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F}
variable (f : A ⟶ B)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev coneFoldPairCarrier31 (A B : KoszulBounded31 F) := foldTotalCarrier31 B × foldTotalCarrier31 A

def coneFoldDPair31 : Module.End (P k I) (coneFoldPairCarrier31 A B) :=
  ((foldTotalD31 B).comp (LinearMap.fst _ _ _) + (foldTotalMap31 f).comp (LinearMap.snd _ _ _)).prod
    ((-(foldTotalD31 A)).comp (LinearMap.snd _ _ _))

def coneFoldHPair31 : Module.End (P k I) (coneFoldPairCarrier31 A B) :=
  ((foldTotalH31 B).comp (LinearMap.fst _ _ _)).prod
    ((-(foldTotalH31 A)).comp (LinearMap.snd _ _ _))

theorem coneFoldToPair_d31 :
    (coneFoldToPair31 f).comp (foldTotalD31 (koszulNativeConeObj31 f)) =
      (coneFoldDPair31 f).comp (coneFoldToPair31 f) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change coneFoldToPair31 f (foldTotalD31 (koszulNativeConeObj31 f)
    (foldTotalIn31 (koszulNativeConeObj31 f) i x)) =
      coneFoldDPair31 f (coneFoldToPair31 f (foldTotalIn31 (koszulNativeConeObj31 f) i x))
  rw [foldTotalD_on31,coneFoldToPair_on31,coneFoldToPair_on31]
  apply Prod.ext
  · change foldTotalIn31 B (i+1) (B.base.cochain.d i x.1 + f.val.app (i+1) x.2) =
      foldTotalD31 B (foldTotalIn31 B i x.1) + foldTotalMap31 f (foldTotalIn31 A (i+1) x.2)
    rw [map_add,foldTotalD_on31,foldTotalMap_on31]
  · change foldTotalIn31 A (i+1+1) (-(A.base.cochain.d (i+1) x.2)) =
      -(foldTotalD31 A (foldTotalIn31 A (i+1) x.2))
    rw [map_neg,foldTotalD_on31]

theorem foldTotalH_back31 (X : KoszulBounded31 F) (i : ℤ) (z : X.base.cochain.X (i+1)) :
    foldTotalH31 X (foldTotalIn31 X (i+1) z) = foldTotalIn31 X i (koszulBack31 X i z) := by
  rw [foldTotalH_on31]
  exact (foldTotalIn_cast31 X (koszulBackDegree31 i) _).symm

theorem coneFoldH_back31 (i : ℤ) (z : (koszulNativeConeObj31 f).base.cochain.X (i+1)) :
    foldTotalH31 (koszulNativeConeObj31 f) (foldTotalIn31 (koszulNativeConeObj31 f) (i+1) z) =
      foldTotalIn31 (koszulNativeConeObj31 f) i (koszulNativeConeBack31 f i z) := by
  rw [foldTotalH_on31]
  let X := koszulNativeConeObj31 f
  let H : KoszulIndexed31 X.base F :=
    ⟨koszulNativeConeBack31 f,koszulNativeConeBack_square31 f,koszulNativeConeBack_d31 f⟩
  exact (foldTotalIn_cast31 X (koszulBackDegree31 i) (X.action.h (i+1) z)).symm.trans
    (congrArg (foldTotalIn31 X i) (koszulIndexedForward_read31 X.base H i z))

theorem coneFoldToPair_h31 :
    (coneFoldToPair31 f).comp (foldTotalH31 (koszulNativeConeObj31 f)) =
      (coneFoldHPair31 (A:=A) (B:=B)).comp (coneFoldToPair31 f) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i=j+1 := ⟨i-1,by omega⟩
  intro x
  change coneFoldToPair31 f (foldTotalH31 (koszulNativeConeObj31 f)
    (foldTotalIn31 (koszulNativeConeObj31 f) (j+1) x)) =
      coneFoldHPair31 (A:=A) (B:=B) (coneFoldToPair31 f (foldTotalIn31 (koszulNativeConeObj31 f) (j+1) x))
  rw [coneFoldH_back31,coneFoldToPair_on31,coneFoldToPair_on31]
  apply Prod.ext
  · exact (foldTotalH_back31 B j x.1).symm
  · change foldTotalIn31 A (j+1) (-(koszulBack31 A (j+1) x.2)) =
      -(foldTotalH31 A (foldTotalIn31 A (j+1+1) x.2))
    rw [map_neg,foldTotalH_back31]

def coneFoldCurvedPair31 : Module.End (P k I) (coneFoldPairCarrier31 A B) :=
  coneFoldDPair31 f + coneFoldHPair31 (A:=A) (B:=B)

theorem coneFoldToPair_curved31 :
    (coneFoldToPair31 f).comp (foldTotalCurved31 (koszulNativeConeObj31 f)) =
      (coneFoldCurvedPair31 f).comp (coneFoldToPair31 f) := by
  rw [foldTotalCurved31,coneFoldCurvedPair31,LinearMap.comp_add,LinearMap.add_comp,coneFoldToPair_d31,coneFoldToPair_h31]

def coneFoldParityPair31 (p : ℤ) : Module.End (P k I) (coneFoldPairCarrier31 A B) :=
  ((foldParityProject31 B p).comp (LinearMap.fst _ _ _)).prod
    ((foldParityProject31 A (p+1)).comp (LinearMap.snd _ _ _))

theorem coneFoldToPair_parity31 (p : ℤ) :
    (coneFoldToPair31 f).comp (foldParityProject31 (koszulNativeConeObj31 f) p) =
      (coneFoldParityPair31 (A:=A) (B:=B) p).comp (coneFoldToPair31 f) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change coneFoldToPair31 f (foldParityProject31 (koszulNativeConeObj31 f) p
      (foldTotalIn31 (koszulNativeConeObj31 f) i x)) =
    coneFoldParityPair31 p (coneFoldToPair31 f (foldTotalIn31 (koszulNativeConeObj31 f) i x))
  rw [foldParityProject_on31,coneFoldToPair_on31]
  change coneFoldToPair31 f (if i%2=p%2 then (foldTotalIn31 (koszulNativeConeObj31 f) i x) else 0) =
    (foldParityProject31 B p (foldTotalIn31 B i x.1),
      foldParityProject31 A (p+1) (foldTotalIn31 A (i+1) x.2))
  rw [foldParityProject_on31,foldParityProject_on31]
  by_cases h : i%2=p%2
  · have h' : (i+1)%2=(p+1)%2 := by omega
    rw [if_pos h,if_pos h,if_pos h',coneFoldToPair_on31]
  · have h' : (i+1)%2≠(p+1)%2 := by omega
    simp only [if_neg h,if_neg h',map_zero]

#print axioms coneFoldToPair_d31
#print axioms coneFoldH_back31
#print axioms coneFoldToPair_h31
#print axioms coneFoldToPair_curved31
#print axioms coneFoldToPair_parity31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
