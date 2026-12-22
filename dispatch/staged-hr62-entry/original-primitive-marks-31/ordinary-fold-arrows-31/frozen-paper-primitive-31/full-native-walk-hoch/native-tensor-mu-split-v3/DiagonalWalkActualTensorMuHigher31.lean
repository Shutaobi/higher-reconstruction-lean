import HigherReconstruction.DiagonalWalkActualTensorMuBase31

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y z d x₀ : S} {p q j n : ℤ}
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 149000

theorem nativeHochMuTensor_higher31 (a : (L.hom d z).X p) (b : (L.hom y d).X q)
    (c : (L.hom x y).X j) (s : NativeHochShape31 S x₀ x) (z' : nativeHochTuple31 L s) :
    let t := NativeHochShape31.cons (z:=z) p (.cons (z:=d) q (.cons (z:=y) j s))
    nativeHochMuTensor31 L x₀ z t (nativeHochPureTensor31 t (a,(b,(c,z'))))=0 := by
  let t : NativeHochShape31 S x₀ z := .cons p (.cons (z:=d) q (.cons (z:=y) j s))
  let A : nativeHochTuple31 L t := (a,(b,(c,z')))
  let w : Walk L x₀ z := .cons a (.cons b (.cons c (nativeHochFill31 L s z')))
  have hw : nativeHochFill31 L t A=w := rfl
  have h' : w.deg+(1+1)=nativeHochDeg31 t+(1+1) :=
    (congrArg (fun w : Walk L x₀ z => w.deg+(1+1)) hw.symm).trans
      (congrArg (fun d : ℤ => d+(1+1)) (nativeHochFill_deg31 t A))
  exact (nativeHochMuTensor_readFilled31 (L:=L) t A w hw rfl h').trans
    (nativeStructure31_higher a b c (nativeHochFill31 L s z') h')

#print axioms nativeHochMuTensor_higher31

end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
