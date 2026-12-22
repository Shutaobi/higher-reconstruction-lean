import HigherReconstruction.DiagonalWalkNativeHochTensorJacobiCoeffs31
import HigherReconstruction.DiagonalWalkNativeLowenMuJacobiOnly31

/-! Exact application of the published shifted Jacobi identity on
the ordinary full tensor Hochschild operation, with the actual μ.
The passage to the original Walk and both integer regradings are
proved on the full original coefficient family. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y : S} {p q n : ℤ}
set_option maxHeartbeats 1530000
set_option synthInstance.maxHeartbeats 157000

def nativeHochTensorAdMu31 (F : NativeHochTensorCochains31 L (p+1)) :
    NativeHochTensorCochains31 L ((p+1)+1) :=
  (show 1+p+1=(p+1)+1 from by omega) ▸ nativeHochTensorCommOp31 (p:=1) (q:=p) (nativeHochMuTensor31 L) F

theorem nativeHochTensorAdMu_exact31 (F : NativeHochTensorCochains31 L (p+1)) :
    @Eq (TermsAt L ((p+1)+1))
      (@nativeHochTerms_ofTensor31 k _ S L ((p+1)+1) (nativeHochTensorAdMu31 F))
      (@nativeCommMu31 k _ S L p (nativeHochTerms_ofTensor31 F)) := by
  funext x y n w h
  unfold nativeHochTensorAdMu31
  rw [nativeHochTerms_ofTensor_regradeRead31,nativeHochTerms_ofTensor_commOp31,nativeHochTerms_ofTensor_mu31]
  rfl

def nativeHochTensorJacobiL31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1)) :
    NativeHochTensorCochains31 L ((p+q+1)+1) :=
  (show (p+1)+q+1=(p+q+1)+1 from by omega) ▸
    nativeHochTensorCommOp31 (p:=p+1) (q:=q) (nativeHochTensorAdMu31 F) G

def nativeHochTensorJacobiR31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1)) :
    NativeHochTensorCochains31 L ((p+q+1)+1) :=
  (show p+(q+1)+1=(p+q+1)+1 from by omega) ▸
    nativeHochTensorCommOp31 (p:=p) (q:=q+1) F (nativeHochTensorAdMu31 G)

theorem nativeHochTensorJacobiL_read31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1))
    (w : Walk L x y) (h : w.deg+((p+q+1)+1)=n) :
    nativeHochTerms_ofTensor31 (nativeHochTensorJacobiL31 F G) w h =
      commutator (p:=p+1) (q:=q) (nativeCommMu31 (nativeHochTerms_ofTensor31 F))
        (nativeHochTerms_ofTensor31 G) w (by omega) := by
  unfold nativeHochTensorJacobiL31
  rw [nativeHochTerms_ofTensor_regradeRead31,nativeHochTerms_ofTensor_commOp31,nativeHochTensorAdMu_exact31]

theorem nativeHochTensorJacobiR_read31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1))
    (w : Walk L x y) (h : w.deg+((p+q+1)+1)=n) :
    nativeHochTerms_ofTensor31 (nativeHochTensorJacobiR31 F G) w h =
      commutator (p:=p) (q:=q+1) (nativeHochTerms_ofTensor31 F)
        (nativeCommMu31 (nativeHochTerms_ofTensor31 G)) w (by omega) := by
  unfold nativeHochTensorJacobiR31
  rw [nativeHochTerms_ofTensor_regradeRead31,nativeHochTerms_ofTensor_commOp31,nativeHochTensorAdMu_exact31]

/-- Lowen §§2.2–2.3, only the shifted Jacobi instance with the
specified structural μ on the left, on the complete tensor family. -/
def LiteralOrdinaryTensorMuJacobi31 (L : Table.{u,max u v,w} k S) : Prop :=
  ∀ (p q : ℤ) (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1)),
    nativeHochTensorAdMu31 (p:=p+q) (nativeHochTensorCommOp31 F G) =
      nativeHochTensorJacobiL31 F G+twist p (nativeHochTensorJacobiR31 F G)

theorem LiteralOrdinaryTensorMuJacobi31.toNative (J : LiteralOrdinaryTensorMuJacobi31 L) :
    LiteralLowenMuJacobiOnly31 L := by
  intro p q f g hf hg x y n w h
  let F := nativeHochTensor_ofTerms31 f hf
  let G := nativeHochTensor_ofTerms31 g hg
  have ef : @Eq (TermsAt L (p+1)) (@nativeHochTerms_ofTensor31 k _ S L (p+1) F) (@f) :=
    congrArg Subtype.val ((nativeHochTensorEquiv31 L (p+1)).left_inv ⟨f,hf⟩)
  have eg : @Eq (TermsAt L (q+1)) (@nativeHochTerms_ofTensor31 k _ S L (q+1) G) (@g) :=
    congrArg Subtype.val ((nativeHochTensorEquiv31 L (q+1)).left_inv ⟨g,hg⟩)
  have H : nativeHochTerms_ofTensor31
      (nativeHochTensorAdMu31 (p:=p+q) (nativeHochTensorCommOp31 F G)) w h =
        nativeHochTerms_ofTensor31 (nativeHochTensorJacobiL31 F G+twist p (nativeHochTensorJacobiR31 F G)) w h :=
    congrArg (fun Z : NativeHochTensorCochains31 L ((p+q+1)+1) => nativeHochTerms_ofTensor31 Z w h) (J p q F G)
  rw [nativeHochTensorAdMu_exact31,nativeHochTerms_ofTensor_commOp31,
    nativeHochTerms_ofTensor_addRead31,nativeHochTerms_ofTensor_twistRead31,
    nativeHochTensorJacobiL_read31,nativeHochTensorJacobiR_read31,ef,eg] at H
  exact H

#print axioms nativeHochTensorAdMu_exact31
#print axioms nativeHochTensorJacobiL_read31
#print axioms nativeHochTensorJacobiR_read31
#print axioms LiteralOrdinaryTensorMuJacobi31.toNative
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
