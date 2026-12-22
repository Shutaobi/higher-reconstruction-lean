import HigherReconstruction.DiagonalWalkActualTensorMuBase31

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y z d x₀ : S} {p q j n : ℤ}
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 149000

theorem nativeHochMuTensor_two31 (a : (L.hom y z).X p) (b : (L.hom x y).X q)
    (e : p+q=n)
    (h : nativeHochDeg31 (NativeHochShape31.cons (z:=z) p (.cons (z:=y) q (.nil x)))+(1+1)=n) :
    let t := NativeHochShape31.cons (z:=z) p (.cons (z:=y) q (.nil x))
    h ▸ nativeHochMuTensor31 L x z t (nativeHochPureTensor31 t (a,(b,PUnit.unit))) =
      rawDiffTransportLM31 (L.hom x z) e (twist (p-1) (L.m rfl a b)) := by
  let t : NativeHochShape31 S x z := .cons p (.cons (z:=y) q (.nil x))
  let A : nativeHochTuple31 L t := (a,(b,PUnit.unit))
  let w : Walk L x z := .cons a (.cons b (.nil x))
  have hw : nativeHochFill31 L t A=w := rfl
  have h' : w.deg+(1+1)=n := h
  exact (nativeHochMuTensor_readFilled31 (L:=L) t A w hw h h').trans (nativeStructure31_two a b h' e)

#print axioms nativeHochMuTensor_two31

end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
