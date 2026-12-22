import HigherReconstruction.DiagonalWalkNativeHochTensorEquiv31
import HigherReconstruction.DiagonalWalkNativeStructureMultilinear31

/-! The old signed structural μ on the full actual tensor family.
This is verified for arity 0, 1, 2 and every ≥3 using the original
composable shape and the exact integer degree transports. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y z d x₀ : S} {p q j n : ℤ}
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 153000

def nativeHochMuTensor31 (L : Table.{u,max u v,w} k S) : NativeHochTensorCochains31 L (1+1) :=
  nativeHochTensor_ofTerms31 (nativeStructure31 L) (nativeStructure31_multilinear L)

theorem nativeHochMuTensor_read31 (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s)
    (h : nativeHochDeg31 s+(1+1)=n) :
    h ▸ nativeHochMuTensor31 L x y s (nativeHochPureTensor31 s a) =
      nativeStructure31 L (nativeHochFill31 L s a) (by rw [nativeHochFill_deg31];exact h) := by
  subst n
  exact nativeHochTensor_ofTerms_read31 (nativeStructure31 L) (nativeStructure31_multilinear L) s a

theorem nativeHochMuTensor_nil31 (x : S) :
    nativeHochMuTensor31 L x x (.nil x) (nativeHochPureTensor31 (.nil x) PUnit.unit)=0 :=
  (nativeHochMuTensor_read31 (L:=L) (.nil x) PUnit.unit rfl).trans (nativeStructure31_nil _)

theorem nativeHochMuTensor_one31 (a : (L.hom x y).X p)
    (e : p+1=n) (h : nativeHochDeg31 (NativeHochShape31.cons (z:=y) p (.nil x))+(1+1)=n) :
    let t := NativeHochShape31.cons (z:=y) p (.nil x)
    h ▸ nativeHochMuTensor31 L x y t (nativeHochPureTensor31 t (a,PUnit.unit)) =
      rawDiffTransportLM31 (L.hom x y) e (-(L.hom x y).d p a) := by
  let t := NativeHochShape31.cons (z:=y) p (.nil x)
  let A : nativeHochTuple31 L t := (a,PUnit.unit)
  have hf : nativeHochFill31 L t A=Walk.cons a (.nil x) := rfl
  have h' : (Walk.cons a (.nil x)).deg+(1+1)=n := by
    rw [←hf,nativeHochFill_deg31]
    exact h
  calc
    _ = nativeStructure31 L (nativeHochFill31 L t A) (by rw [nativeHochFill_deg31];exact h) :=
      nativeHochMuTensor_read31 (L:=L) t A h
    _ = nativeStructure31 L (.cons a (.nil x)) h' := term_congr (nativeStructure31 L) hf
    _ = _ := nativeStructure31_one a h' e

theorem nativeHochMuTensor_two31 (a : (L.hom y z).X p) (b : (L.hom x y).X q)
    (e : p+q=n)
    (h : nativeHochDeg31 (NativeHochShape31.cons (z:=z) p (.cons (z:=y) q (.nil x)))+(1+1)=n) :
    let t := NativeHochShape31.cons (z:=z) p (.cons (z:=y) q (.nil x))
    h ▸ nativeHochMuTensor31 L x z t (nativeHochPureTensor31 t (a,(b,PUnit.unit))) =
      rawDiffTransportLM31 (L.hom x z) e (twist (p-1) (L.m rfl a b)) := by
  let t := NativeHochShape31.cons (z:=z) p (.cons (z:=y) q (.nil x))
  let A : nativeHochTuple31 L t := (a,(b,PUnit.unit))
  let W := Walk.cons a (.cons b (.nil x))
  have hf : nativeHochFill31 L t A=W := rfl
  have h' : W.deg+(1+1)=n := by
    rw [←hf,nativeHochFill_deg31]
    exact h
  calc
    _ = nativeStructure31 L (nativeHochFill31 L t A) (by rw [nativeHochFill_deg31];exact h) :=
      nativeHochMuTensor_read31 (L:=L) t A h
    _ = nativeStructure31 L W h' := term_congr (nativeStructure31 L) hf
    _ = _ := nativeStructure31_two a b h' e

theorem nativeHochMuTensor_higher31 (a : (L.hom d z).X p) (b : (L.hom y d).X q)
    (c : (L.hom x y).X j) (s : NativeHochShape31 S x₀ x) (z' : nativeHochTuple31 L s) :
    let t := NativeHochShape31.cons (z:=z) p (.cons (z:=d) q (.cons (z:=y) j s))
    nativeHochMuTensor31 L x₀ z t (nativeHochPureTensor31 t (a,(b,(c,z'))))=0 := by
  let t := NativeHochShape31.cons (z:=z) p (.cons (z:=d) q (.cons (z:=y) j s))
  let A : nativeHochTuple31 L t := (a,(b,(c,z')))
  let W := Walk.cons a (.cons b (.cons c (nativeHochFill31 L s z')))
  have hf : nativeHochFill31 L t A=W := rfl
  have h' : W.deg+(1+1)=nativeHochDeg31 t+(1+1) :=
    (congrArg (fun u : Walk L x₀ z => u.deg+(1+1)) hf.symm).trans
      (congrArg (·+(1+1)) (nativeHochFill_deg31 t A))
  calc
    _ = nativeStructure31 L (nativeHochFill31 L t A) (by rw [nativeHochFill_deg31]) :=
      nativeHochMuTensor_read31 (L:=L) t A rfl
    _ = nativeStructure31 L W h' := term_congr (nativeStructure31 L) hf
    _ = _ := nativeStructure31_higher a b c (nativeHochFill31 L s z') h' 

#print axioms nativeHochMuTensor_read31
#print axioms nativeHochMuTensor_nil31
#print axioms nativeHochMuTensor_one31
#print axioms nativeHochMuTensor_two31
#print axioms nativeHochMuTensor_higher31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
