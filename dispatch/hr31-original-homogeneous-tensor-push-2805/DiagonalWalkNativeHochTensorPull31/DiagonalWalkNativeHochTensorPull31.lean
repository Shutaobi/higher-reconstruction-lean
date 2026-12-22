import HigherReconstruction.DiagonalWalkNativeHochTensorEquiv31
import HigherReconstruction.DiagonalWalkNativeHochTensorMap31
import HigherReconstruction.DiagonalWalkRawRestriction31

/-! Literal full restriction is exactly the ordinary tensor cochain
restriction on every pure input. The output is the actual image under
the full embedding, with its proof-equal total degree. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable {F : L.Embedding M} {x y : S} {r : ℤ}
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 153000

theorem nativeHochTermDegreeTransport31 (f : TermsAt L r) (w : Walk L x y)
    {i j : ℤ} (h : w.deg+r=i) (e : i=j) :
    (e ▸ f w h)=f w (h.trans e) := by
  subst j
  rfl

theorem nativeHochTensorPull_pure31 (q : Total F) (G : RawTerms31 M r)
    (hf : Multilinear (rawCoeff31 G)) (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s) :
    F.push x y (nativeHochDeg31 s+r)
      (nativeHochTensor_ofTerms31 (rawCoeff31 (rawPull31 q r G)) (rawPull31_multilinear q G hf)
        x y s (nativeHochPureTensor31 s a)) =
      (congrArg (·+r) (nativeHochShapeMap_deg31 F s)) ▸
        nativeHochTensor_ofTerms31 (rawCoeff31 G) hf (F.obj x) (F.obj y) (nativeHochShapeMap31 F s)
          (nativeHochTensorMap31 F s (nativeHochPureTensor31 s a)) := by
  let t := nativeHochShapeMap31 F s
  let b := nativeHochTupleMap31 F s a
  let w := nativeHochFill31 L s a
  let W := nativeHochFill31 M t b
  let E := nativeHochTensor_ofTerms31 (rawCoeff31 G) hf (F.obj x) (F.obj y) t
  have h : w.deg+r=nativeHochDeg31 s+r := congrArg (·+r) (nativeHochFill_deg31 s a)
  have e : nativeHochDeg31 t+r=nativeHochDeg31 s+r := congrArg (·+r) (nativeHochShapeMap_deg31 F s)
  have h' : W.deg+r=nativeHochDeg31 t+r := congrArg (·+r) (nativeHochFill_deg31 t b)
  have hmap : (w.map F).deg+r=nativeHochDeg31 s+r := by
    rw [deg_map]
    exact h
  calc
    _ = F.push x y (nativeHochDeg31 s+r) (rawCoeff31 (rawPull31 q r G) w h) :=
      congrArg (F.push x y (nativeHochDeg31 s+r))
        (nativeHochTensor_ofTerms_read31 _ (rawPull31_multilinear q G hf) s a)
    _ = rawCoeff31 G (w.map F) hmap := rawPull31_fits q G w h
    _ = rawCoeff31 G W (h'.trans e) :=
      term_congr (rawCoeff31 G) (ea:=hmap) (eb:=h'.trans e) (nativeHochFill_map31 F s a)
    _ = e ▸ rawCoeff31 G W h' := (nativeHochTermDegreeTransport31 (rawCoeff31 G) W h' e).symm
    _ = e ▸ E (nativeHochPureTensor31 t b) :=
      congrArg (fun z => e ▸ z) (nativeHochTensor_ofTerms_read31 (rawCoeff31 G) hf t b).symm
    _ = _ := congrArg (fun x => e ▸ E x) (nativeHochTensorMap_pure31 F s a).symm

#print axioms nativeHochTermDegreeTransport31
#print axioms nativeHochTensorPull_pure31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
