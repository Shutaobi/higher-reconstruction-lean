import HigherReconstruction.DiagonalKellerNativeHochBarSidePrefixedTouchingBoth21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorPrefixedAATouchSignedReads21

/-! The two actual numbered overlapping A/A paths under one fixed
original prefix have opposite reads in the literal exterior Total
in total degree (n+1)+1. This statement operates on the original
native tuples; both paths have actual successors, not a default
zero from a failed lookup. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorPrefixedAATouch_paths_cancel21 {b₀ : T} {a₀ a₁ a₂ a₃ a₄ : S}
    (I : NativeGraphKellerIndex21 b₀ a₀) (v : NativeHochShape31 S a₃ a₄) (n j r d p q s : ℤ)
    (o : (L.hom a₄ a).X j) (w : nativeHochTuple31 L v) (t : nativeHochTuple31 L I.aPrefix)
    (Y : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix)
    (y : (M.hom b b₀).X r)
    (x₀ : (L.hom a₂ a₃).X p) (x₁ : (L.hom a₁ a₂).X q) (x₂ : (L.hom a₀ a₁).X s) :
    let S₁ := NativeHochShape31.cons (z:=a₁) s I.aPrefix
    let S₂ := NativeHochShape31.cons (z:=a₂) q S₁
    let S₃ := NativeHochShape31.cons (z:=a₃) p S₂
    let input : Σ W : NativeHochShape31 S I.cutA a₃, nativeHochTuple31 L W :=
      ⟨S₃,(x₀,(x₁,(x₂,t)))⟩
    let place := nativeKellerSidePairPrefixTuple21 L v w (x:=I.cutA)
    let h := nativeHochLength31 v
    let N := (n+1)+1
    let read (Q : Σ W : NativeHochShape31 S I.cutA a₄, nativeHochTuple31 L W) :=
      let J : NativeGraphKellerIndex21 b₀ a₄ := ⟨I.cutA,I.cutB,Q.1,I.middleDegree,I.bSuffix⟩
      nativeKellerMixedBarExteriorTotalRead21 F a b N J j r
        (o ⊗ₜ[k] ((nativeHochPureTensor31 (L:=L) Q.1 Q.2 ⊗ₜ[k] Y) ⊗ₜ[k] y))
    ∃ (z₀ z₁ : NativeKellerMixedBarExteriorTotal21 F a b N),
      (((nativeKellerSidePairTupleReadAt21 L d h (place input)).bind
        (nativeKellerSidePairTupleReadAt21 L d h)).map read=some z₀) ∧
      (((nativeKellerSidePairTupleReadAt21 L d (h+1) (place input)).bind
        (nativeKellerSidePairTupleReadAt21 L d h)).map read=some z₁) ∧
      z₀+z₁=0 := by
  intro S₁ S₂ S₃ input place h N read
  let θ := d+nativeHochDeg31 v
  let u := twist (θ+(p-1)) (L.m (rfl : p+q=p+q) x₀ x₁)
  let z := twist (θ+(p-1)+(q-1)) (L.m (rfl : q+s=q+s) x₁ x₂)
  let lval := twist (θ+(p+q-1)) (L.m (rfl : (p+q)+s=(p+q)+s) u x₂)
  let rval := twist (θ+(p-1)) (L.m (rfl : p+(q+s)=p+(q+s)) x₀ z)
  let lo : Σ W : NativeHochShape31 S I.cutA a₃, nativeHochTuple31 L W :=
    ⟨.cons (z:=a₃) ((p+q)+s) I.aPrefix,(lval,t)⟩
  let ro : Σ W : NativeHochShape31 S I.cutA a₃, nativeHochTuple31 L W :=
    ⟨.cons (z:=a₃) (p+(q+s)) I.aPrefix,(rval,t)⟩
  let W := nativeHochPureTensor31 (L:=L) v w
  let U := nativeHochPureTensor31 (L:=L) I.aPrefix t
  let z₀ := nativeKellerMixedBarExteriorAPrefixedScalarRead21 F a b I v N j r ((p+q)+s) o W U Y y lval
  let z₁ := nativeKellerMixedBarExteriorAPrefixedScalarRead21 F a b I v N j r (p+(q+s)) o W U Y y rval
  have paths :
      ((nativeKellerSidePairTupleReadAt21 L d h (place input)).bind
        (nativeKellerSidePairTupleReadAt21 L d h)=some (place lo)) ∧
      ((nativeKellerSidePairTupleReadAt21 L d (h+1) (place input)).bind
        (nativeKellerSidePairTupleReadAt21 L d h)=some (place ro)) :=
    nativeKellerSidePairTupleReadAt_prefixedTouchingBoth21 L v I.aPrefix w t d p q s x₀ x₁ x₂
  have h₀ : read (place lo)=z₀ :=
    (nativeKellerMixedBarExteriorAPrefixedScalarRead_pure21 F a b I v N j r ((p+q)+s) o w t Y y lval).symm
  have h₁ : read (place ro)=z₁ :=
    (nativeKellerMixedBarExteriorAPrefixedScalarRead_pure21 F a b I v N j r (p+(q+s)) o w t Y y rval).symm
  refine ⟨z₀,z₁,?_,?_,?_⟩
  · exact (congrArg (Option.map read) paths.1).trans (congrArg Option.some h₀)
  · exact (congrArg (Option.map read) paths.2).trans (congrArg Option.some h₁)
  · exact nativeKellerMixedBarExteriorPrefixedAATouch_signedReads21 F a b I v N j r d p q s o W U Y y x₀ x₁ x₂

#print axioms nativeKellerMixedBarExteriorPrefixedAATouch_paths_cancel21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
