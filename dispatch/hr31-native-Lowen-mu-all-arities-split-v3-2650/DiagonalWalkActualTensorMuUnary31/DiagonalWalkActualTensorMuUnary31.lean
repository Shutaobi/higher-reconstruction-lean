import HigherReconstruction.DiagonalWalkActualTensorMuBase31

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y z d x₀ : S} {p q j n : ℤ}
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 149000

theorem nativeHochMuTensor_one31 (a : (L.hom x y).X p)
    (e : p+1=n) (h : nativeHochDeg31 (NativeHochShape31.cons (z:=y) p (.nil x))+(1+1)=n) :
    let t := NativeHochShape31.cons (z:=y) p (.nil x)
    h ▸ nativeHochMuTensor31 L x y t (nativeHochPureTensor31 t (a,PUnit.unit)) =
      rawDiffTransportLM31 (L.hom x y) e (-(L.hom x y).d p a) := by
  let t : NativeHochShape31 S x y := .cons p (.nil x)
  let A : nativeHochTuple31 L t := (a,PUnit.unit)
  let w : Walk L x y := .cons a (.nil x)
  have hw : nativeHochFill31 L t A=w := rfl
  have h' : w.deg+(1+1)=n := h
  exact (nativeHochMuTensor_readFilled31 (L:=L) t A w hw h h').trans (nativeStructure31_one a h' e)

#print axioms nativeHochMuTensor_one31

end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
