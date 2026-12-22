import HigherReconstruction.DiagonalWalkNativeOrdinaryLowenTensorCochain31
import HigherReconstruction.DiagonalWalkActualTensorNegativeComm31

/-! Exact textual Lowen §2.6(9) differential on the very same full
ordinary tensor product; all shapes and all coefficients, no named
Keller or Lowen Jacobi premise. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y : S} {p : ℤ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 156000

theorem nativeOrdinaryLowenBTensor_linear31 (L : Table.{u,max u v,w} k S) :
    Multilinear (nativeOrdinaryLowenB31 L) := by
  change Multilinear (nativeTermsNeg31 (nativeHochArityGauge31 (nativeStructure31 L)))
  intro x y z d j n v u h
  exact nativeTermsNeg31_multilinear
    (nativeHochArityGauge_multilinear31 (nativeStructure31_multilinear L)) v u h

def nativeOrdinaryLowenBTensor31 (L : Table.{u,max u v,w} k S) :
    NativeHochTensorCochains31 L (1+1) :=
  nativeHochTensor_ofTerms31 (nativeOrdinaryLowenB31 L) (nativeOrdinaryLowenBTensor_linear31 L)

theorem nativeOrdinaryLowenBTensor_read31 (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s) :
    nativeOrdinaryLowenBTensor31 L x y s (nativeHochPureTensor31 s a) =
      nativeOrdinaryLowenB31 L (nativeHochFill31 L s a) (by rw [nativeHochFill_deg31]) :=
  nativeHochTensor_ofTerms_read31 (nativeOrdinaryLowenB31 L) (nativeOrdinaryLowenBTensor_linear31 L) s a

theorem nativeOrdinaryLowenBTensor_ofTerms31 (L : Table.{u,max u v,w} k S) :
    @Eq (TermsAt L (1+1)) (@nativeHochTerms_ofTensor31 k _ S L (1+1) (nativeOrdinaryLowenBTensor31 L))
      (@nativeOrdinaryLowenB31 k _ S L) :=
  congrArg Subtype.val ((nativeHochTensorEquiv31 L (1+1)).left_inv
    ⟨nativeOrdinaryLowenB31 L,nativeOrdinaryLowenBTensor_linear31 L⟩)

theorem nativeOrdinaryLowenTensorD_comm31 (R : NativeHochTensorCochains31 L (p+1)) :
    (nativeOrdinaryLowenTensorCochain31 L).d (p+1) R =
      nativeHochTensorShift31 (show 1+p+1=(p+1)+1 from by omega)
        (nativeHochTensorCommOp31 (p:=1) (q:=p) (nativeOrdinaryLowenBTensor31 L) R) := by
  obtain ⟨f,rfl⟩ := (nativeHochActualTensorLinear31 L (p+1)).surjective R
  let E := nativeHochActualTensorLinear31 L (p+1)
  let e : 1+p+1=(p+1)+1 := by omega
  have hF : @Eq (TermsAt L (p+1))
      (@nativeHochTerms_ofTensor31 k _ S L (p+1) (E f)) (@rawCoeff31 k _ S L (p+1) f.val) :=
    congrArg Subtype.val ((nativeHochTensorEquiv31 L (p+1)).left_inv ⟨rawCoeff31 f.val,f.property⟩)
  funext x y s
  apply nativeHochTensor_ext31 s
  intro a
  let w := nativeHochFill31 L s a
  have h : w.deg+((p+1)+1)=nativeHochDeg31 s+((p+1)+1) :=
    congrArg (·+((p+1)+1)) (nativeHochFill_deg31 s a)
  have hm := nativeHochTensorComm_shift_read31 (nativeOrdinaryLowenBTensor31 L) (E f) e s a
  rw [nativeOrdinaryLowenBTensor_ofTerms31,hF] at hm
  calc
    _ = nativeHochActualTensorLinear31 L ((p+1)+1) ((nativeOrdinaryLowenCochain31 L).d (p+1) f)
        x y s (nativeHochPureTensor31 s a) :=
      congrArg (fun T : NativeHochTensorCochains31 L ((p+1)+1) => T x y s (nativeHochPureTensor31 s a))
        (nativeOrdinaryLowenTensorCochain_comm31 f)
    _ = rawCoeff31 ((nativeOrdinaryLowenCochain31 L).d (p+1) f).val w h :=
      nativeHochActualTensor_read31 ((p+1)+1) ((nativeOrdinaryLowenCochain31 L).d (p+1) f) s a
    _ = commutator (nativeOrdinaryLowenB31 L) (rawCoeff31 f.val) w (by omega) :=
      nativeOrdinaryLowenCochain_read31 f w h
    _ = _ := hm.symm

#print axioms nativeOrdinaryLowenBTensor_linear31
#print axioms nativeOrdinaryLowenBTensor_read31
#print axioms nativeOrdinaryLowenBTensor_ofTerms31
#print axioms nativeOrdinaryLowenTensorD_comm31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
