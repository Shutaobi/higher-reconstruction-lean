import HigherReconstruction.DiagonalWalkNativeHochTensorBrace31
import HigherReconstruction.DiagonalWalkNativeBraceInputClosure31

/-! The actual signed brace and its commutator as full tensors,
using the native proof of input-slot closure. Their evaluation on
every original homogeneous pure tensor is the exact old signed formula. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y : S} {p q : ℤ}
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 152000

theorem nativeHochTensorBraceTerms_multilinear31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1)) :
    Multilinear (nativeHochTensorBraceTerms31 F G) := by
  have e : @Eq (TermsAt L (p+q+1)) (@nativeHochTensorBraceTerms31 k _ S L p q F G)
      (@brace k _ S L p q (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G)) := by
    funext x y n w h
    exact nativeHochTensorBraceTerms_agrees31 F G w h
  rw [e]
  intro x y z d j n v u h
  exact nativeBrace_slotClosed31 (nativeHochTerms_ofTensor_linear31 F)
    (nativeHochTerms_ofTensor_linear31 G) v u h

theorem nativeHochTensorCommTerms_multilinear31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1)) :
    Multilinear (nativeHochTensorCommTerms31 F G) := by
  have h : @Eq (TermsAt L (p+q+1)) (@nativeHochTensorCommTerms31 k _ S L p q F G)
      (@commutator k _ S L p q (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G)) := by
    funext x y n w h
    exact nativeHochTensorCommTerms_agrees31 F G w h
  rw [h]
  intro x y z d j n v u h
  exact nativeCommutator_slotClosed31 (nativeHochTerms_ofTensor_linear31 F)
    (nativeHochTerms_ofTensor_linear31 G) v u h

def nativeHochTensorBraceOp31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1)) :
    NativeHochTensorCochains31 L (p+q+1) :=
  nativeHochTensor_ofTerms31 (nativeHochTensorBraceTerms31 F G) (nativeHochTensorBraceTerms_multilinear31 F G)

def nativeHochTensorCommOp31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1)) :
    NativeHochTensorCochains31 L (p+q+1) :=
  nativeHochTensor_ofTerms31 (nativeHochTensorCommTerms31 F G) (nativeHochTensorCommTerms_multilinear31 F G)

theorem nativeHochTensorBraceOp_read31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1))
    (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s) :
    nativeHochTensorBraceOp31 F G x y s (nativeHochPureTensor31 s a) =
      brace (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) (nativeHochFill31 L s a)
        (by rw [nativeHochFill_deg31]) :=
  (nativeHochTensor_ofTerms_read31 (nativeHochTensorBraceTerms31 F G)
    (nativeHochTensorBraceTerms_multilinear31 F G) s a).trans
      (nativeHochTensorBraceTerms_agrees31 F G (nativeHochFill31 L s a) _)

theorem nativeHochTensorCommOp_read31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1))
    (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s) :
    nativeHochTensorCommOp31 F G x y s (nativeHochPureTensor31 s a) =
      commutator (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) (nativeHochFill31 L s a)
        (by rw [nativeHochFill_deg31]) :=
  (nativeHochTensor_ofTerms_read31 (nativeHochTensorCommTerms31 F G)
    (nativeHochTensorCommTerms_multilinear31 F G) s a).trans
      (nativeHochTensorCommTerms_agrees31 F G (nativeHochFill31 L s a) _)

#print axioms nativeHochTensorBraceTerms_multilinear31
#print axioms nativeHochTensorCommTerms_multilinear31
#print axioms nativeHochTensorBraceOp_read31
#print axioms nativeHochTensorCommOp_read31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
