import HigherReconstruction.DiagonalKellerNativeHochBarSidePairUnderPrefixLookup21
import HigherReconstruction.DiagonalKellerNativeHochBarSideFirstTwoOverlap21

/-! The two overlapping horizontal paths below an arbitrary original
prefix. Their first occurrences are at its A-side pair rank and the
next rank. After either contraction the selected successor is again
at that original-prefix rank. Both actual output tuples are read
without reindexing the input or treating tensors as basis words. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights

universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable (N : Table.{u,max u v,w} k S)

private theorem prefixedOverlap_readSome21 {x a y : S}
    (v : NativeHochShape31 S a y) (w : nativeHochTuple31 N v)
    (Q R : Σ U : NativeHochShape31 S x a, nativeHochTuple31 N U)
    (d : ℤ) (i : ℕ) (hp : 0<nativeHochLength31 Q.1)
    (h : nativeKellerSidePairTupleReadAt21 N (d+nativeHochDeg31 v) i Q=some R) :
    nativeKellerSidePairTupleReadAt21 N d (nativeHochLength31 v+i)
      (nativeKellerSidePairPrefixTuple21 N v w Q)=
      some (nativeKellerSidePairPrefixTuple21 N v w R) := by
  rcases Q with ⟨s,t⟩
  exact (nativeKellerSidePairTupleReadAt_underPrefix21 N v s hp w t d i).trans
    (congrArg (Option.map (nativeKellerSidePairPrefixTuple21 N v w)) h)

theorem nativeKellerSidePairTupleReadAt_prefixedTouchingBoth21
    {x a₀ a₁ a₂ a₃ y : S}
    (v : NativeHochShape31 S a₃ y) (s : NativeHochShape31 S x a₀)
    (w : nativeHochTuple31 N v) (t : nativeHochTuple31 N s) (d p q r : ℤ)
    (x₀ : (N.hom a₂ a₃).X p) (x₁ : (N.hom a₁ a₂).X q) (x₂ : (N.hom a₀ a₁).X r) :
    let S₁ := NativeHochShape31.cons (z:=a₁) r s
    let S₂ := NativeHochShape31.cons (z:=a₂) q S₁
    let S₃ := NativeHochShape31.cons (z:=a₃) p S₂
    let input : Σ U : NativeHochShape31 S x a₃, nativeHochTuple31 N U :=
      ⟨S₃,(x₀,(x₁,(x₂,t)))⟩
    let θ := d+nativeHochDeg31 v
    let kA := nativeHochLength31 v
    let u := twist (θ+(p-1)) (N.m (rfl : p+q=p+q) x₀ x₁)
    let z := twist (θ+(p-1)+(q-1)) (N.m (rfl : q+r=q+r) x₁ x₂)
    let l := twist (θ+(p+q-1)) (N.m (rfl : (p+q)+r=(p+q)+r) u x₂)
    let r' := twist (θ+(p-1)) (N.m (rfl : p+(q+r)=p+(q+r)) x₀ z)
    let left : Σ U : NativeHochShape31 S x a₃, nativeHochTuple31 N U :=
      ⟨.cons (z:=a₃) ((p+q)+r) s,(l,t)⟩
    let right : Σ U : NativeHochShape31 S x a₃, nativeHochTuple31 N U :=
      ⟨.cons (z:=a₃) (p+(q+r)) s,(r',t)⟩
    let place := nativeKellerSidePairPrefixTuple21 N v w (x:=x)
    ((nativeKellerSidePairTupleReadAt21 N d kA (place input)).bind
      (nativeKellerSidePairTupleReadAt21 N d kA)=some (place left)) ∧
    ((nativeKellerSidePairTupleReadAt21 N d (kA+1) (place input)).bind
      (nativeKellerSidePairTupleReadAt21 N d kA)=some (place right)) := by
  intro S₁ S₂ S₃ input θ kA u z l r' left right place
  let H₀ : NativeKellerSidePairSite21 S₃ := NativeKellerSidePairSite21.head (a₁:=a₂) (a₂:=a₃) S₁ p q
  let H₁ : NativeKellerSidePairSite21 S₃ := NativeKellerSidePairSite21.tail (z:=a₃) p
    (NativeKellerSidePairSite21.head (a₁:=a₁) (a₂:=a₂) s q r)
  obtain ⟨ts,ht⟩ := nativeKellerSidePairSites_firstTwoOverlap21 (a₁:=a₁) (a₂:=a₂) (a₃:=a₃) s p q r
  have ho : nativeKellerSidePairSites21 S₃=H₀::H₁::ts := ht
  let midL : Σ U : NativeHochShape31 S x a₃, nativeHochTuple31 N U :=
    ⟨.cons (z:=a₃) (p+q) S₁,(u,(x₂,t))⟩
  let midR : Σ U : NativeHochShape31 S x a₃, nativeHochTuple31 N U :=
    ⟨.cons (z:=a₃) p (.cons (z:=a₂) (q+r) s),(x₀,(z,t))⟩
  let getTuple (J : NativeKellerSidePairSite21 S₃) :
      Σ U : NativeHochShape31 S x a₃, nativeHochTuple31 N U :=
    ⟨(nativeKellerSidePairFace21 N J θ).target,nativeKellerSidePairTuples21 N J θ input.2⟩
  have hp₀ : (nativeKellerSidePairSites21 S₃)[0]?=some H₀ := by
    rw [ho,List.getElem?_cons_zero]
  have hp₁ : (nativeKellerSidePairSites21 S₃)[1]?=some H₁ := by
    rw [ho,List.getElem?_cons_succ,List.getElem?_cons_zero]
  have locL : nativeKellerSidePairTupleReadAt21 N θ 0 input=some midL :=
    congrArg (Option.map getTuple) hp₀
  have locR : nativeKellerSidePairTupleReadAt21 N θ 1 input=some midR :=
    congrArg (Option.map getTuple) hp₁
  have nextL : nativeKellerSidePairTupleReadAt21 N θ 0 midL=some left := rfl
  have nextR : nativeKellerSidePairTupleReadAt21 N θ 0 midR=some right := rfl
  have pos : 0<nativeHochLength31 input.1 := Nat.succ_pos _
  have posL : 0<nativeHochLength31 midL.1 := Nat.succ_pos _
  have posR : 0<nativeHochLength31 midR.1 := Nat.succ_pos _
  have hL : nativeKellerSidePairTupleReadAt21 N d kA (place input)=some (place midL) :=
    prefixedOverlap_readSome21 N v w input midL d 0 pos locL
  have hR : nativeKellerSidePairTupleReadAt21 N d (kA+1) (place input)=some (place midR) :=
    prefixedOverlap_readSome21 N v w input midR d 1 pos locR
  have hL' : nativeKellerSidePairTupleReadAt21 N d kA (place midL)=some (place left) :=
    prefixedOverlap_readSome21 N v w midL left d 0 posL nextL
  have hR' : nativeKellerSidePairTupleReadAt21 N d kA (place midR)=some (place right) :=
    prefixedOverlap_readSome21 N v w midR right d 0 posR nextR
  exact ⟨(congrArg (fun t => t.bind (nativeKellerSidePairTupleReadAt21 N d kA)) hL).trans hL',
    (congrArg (fun t => t.bind (nativeKellerSidePairTupleReadAt21 N d kA)) hR).trans hR'⟩

#print axioms nativeKellerSidePairTupleReadAt_prefixedTouchingBoth21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
