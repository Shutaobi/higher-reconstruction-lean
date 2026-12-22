import HigherReconstruction.DiagonalWalkActualTensorD31
import HigherReconstruction.DiagonalWalkActualTensorMu31
import HigherReconstruction.DiagonalWalkNativeHochTensorBraceOperation31

/-! The actual Hochschild differential is −[μ,−] on the *whole*
ordinary tensor product presentation, not just its pure inputs.
Only the fixed shift-degree equality is transported. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y : S} {p q r s : ℤ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 159000

def nativeHochTensorShift31 (e : r=s) (F : NativeHochTensorCochains31 L r) :
    NativeHochTensorCochains31 L s := e ▸ F

theorem nativeHochTensorComm_shift_read31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1))
    (e : (p+q+1)=r) (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s) :
    nativeHochTensorShift31 e (nativeHochTensorCommOp31 F G) x y s (nativeHochPureTensor31 s a) =
      commutator (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) (nativeHochFill31 L s a)
        (by rw [nativeHochFill_deg31,e]) := by
  cases e
  exact nativeHochTensorCommOp_read31 F G s a

theorem nativeHochActualTensorD_negativeComm31 (f : multilinearTerms31 L (p+1)) :
    (nativeHochActualTensorCochain31 L).d (p+1) (nativeHochActualTensorLinear31 L (p+1) f) =
      -nativeHochTensorShift31 (show 1+p+1=(p+1)+1 from by omega)
        (nativeHochTensorCommOp31 (p:=1) (q:=p) (nativeHochMuTensor31 L)
          (nativeHochActualTensorLinear31 L (p+1) f)) := by
  let F := nativeHochMuTensor31 L
  let G := nativeHochActualTensorLinear31 L (p+1) f
  have hF : @Eq (TermsAt L (1+1)) (@nativeHochTerms_ofTensor31 k _ S L (1+1) F)
      (@nativeStructure31 k _ S L) :=
    congrArg Subtype.val ((nativeHochTensorEquiv31 L (1+1)).left_inv
      ⟨nativeStructure31 L,nativeStructure31_multilinear L⟩)
  have hG : @Eq (TermsAt L (p+1)) (@nativeHochTerms_ofTensor31 k _ S L (p+1) G)
      (@rawCoeff31 k _ S L (p+1) f.val) :=
    congrArg Subtype.val ((nativeHochTensorEquiv31 L (p+1)).left_inv ⟨rawCoeff31 f.val,f.property⟩)
  let e : 1+p+1=(p+1)+1 := by omega
  funext x y s
  apply nativeHochTensor_ext31 s
  intro a
  have hD := nativeHochActualTensorD_comm31 f s a rfl
  change ((nativeHochActualTensorCochain31 L).d (p+1) G) x y s (nativeHochPureTensor31 s a) =
    -nativeHochTensorShift31 e (nativeHochTensorCommOp31 F G) x y s (nativeHochPureTensor31 s a)
  exact hD.trans ((congrArg Neg.neg (nativeHochTensorComm_shift_read31 F G e s a)).trans
    (by rw [hF,hG])).symm

#print axioms nativeHochTensorComm_shift_read31
#print axioms nativeHochActualTensorD_negativeComm31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
