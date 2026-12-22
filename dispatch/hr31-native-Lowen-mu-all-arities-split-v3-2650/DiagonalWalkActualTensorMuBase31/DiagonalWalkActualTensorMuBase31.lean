import HigherReconstruction.DiagonalWalkNativeHochTensorEquiv31
import HigherReconstruction.DiagonalWalkNativeStructureMultilinear31

/-! Literal tensor μ, its all-input coordinate readback, and the
empty arity. The positive pure tensor cases have separate modules. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y z d x₀ : S} {p q j n : ℤ}
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 149000

def nativeHochMuTensor31 (L : Table.{u,max u v,w} k S) : NativeHochTensorCochains31 L (1+1) :=
  nativeHochTensor_ofTerms31 (nativeStructure31 L) (nativeStructure31_multilinear L)

theorem nativeHochMuTensor_read31 (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s)
    (h : nativeHochDeg31 s+(1+1)=n) :
    h ▸ nativeHochMuTensor31 L x y s (nativeHochPureTensor31 s a) =
      nativeStructure31 L (nativeHochFill31 L s a) (by rw [nativeHochFill_deg31];exact h) := by
  subst n
  exact nativeHochTensor_ofTerms_read31 (nativeStructure31 L) (nativeStructure31_multilinear L) s a

theorem nativeHochMuTensor_readFilled31 (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s)
    (w : Walk L x y) (e : nativeHochFill31 L s a=w)
    (h : nativeHochDeg31 s+(1+1)=n) (h' : w.deg+(1+1)=n) :
    h ▸ nativeHochMuTensor31 L x y s (nativeHochPureTensor31 s a)=nativeStructure31 L w h' :=
  (nativeHochMuTensor_read31 (L:=L) s a h).trans (term_congr (nativeStructure31 L) (eb:=h') e)

theorem nativeHochMuTensor_nil31 (x : S) :
    nativeHochMuTensor31 L x x (.nil x) (nativeHochPureTensor31 (.nil x) PUnit.unit)=0 :=
  (nativeHochMuTensor_read31 (L:=L) (.nil x) PUnit.unit rfl).trans (nativeStructure31_nil _)

#print axioms nativeHochMuTensor_read31
#print axioms nativeHochMuTensor_readFilled31
#print axioms nativeHochMuTensor_nil31

end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
