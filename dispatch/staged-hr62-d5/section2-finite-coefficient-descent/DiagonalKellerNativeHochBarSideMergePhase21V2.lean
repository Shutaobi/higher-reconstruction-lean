import HigherReconstruction.DiagonalKellerNativeHochBarSideMergeFaces21

/-! The exact finite pure-A merge list after the original left
exterior insertion. Away from the new leading pair, the same slots
occur in the same order, with the same targets and the opposite
linear maps. This is the actual recursive native list, not a set
of target shapes and not yet the full mixed horizontal identity. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}

def nativeKellerBarSideFaceNeg21 (N : Table.{u,max u v,w} k S) {x y : S}
    {s : NativeHochShape31 S x y} (J : NativeKellerBarSideFace21 N s) :
    NativeKellerBarSideFace21 N s where
  target := J.target
  rises := J.rises
  linear := -J.linear

private theorem nativeKellerBarSideFace_sameTarget21
    (N : Table.{u,max u v,w} k S) {x y : S} {s t : NativeHochShape31 S x y}
    {r r' : nativeHochDeg31 t=nativeHochDeg31 s+1}
    {f g : nativeHochTensor31 N s →ₗ[k] nativeHochTensor31 N t}
    (h : f=g) :
    (⟨t,r,f⟩ : NativeKellerBarSideFace21 N s) = ⟨t,r',g⟩ := by
  cases h
  rfl

theorem nativeKellerBarSideFacePrepend_neg21 (N : Table.{u,max u v,w} k S) {x y z : S}
    (p : ℤ) {s : NativeHochShape31 S x y} (J : NativeKellerBarSideFace21 N s) :
    nativeKellerBarSideFacePrepend21 N (z:=z) p (nativeKellerBarSideFaceNeg21 N J) =
    nativeKellerBarSideFaceNeg21 N (nativeKellerBarSideFacePrepend21 N (z:=z) p J) := by
  have h : (nativeKellerBarSideFacePrepend21 N (z:=z) p (nativeKellerBarSideFaceNeg21 N J)).linear =
      -(nativeKellerBarSideFacePrepend21 N (z:=z) p J).linear := by
    apply nativeHochTensor_ext31 (L:=N) (.cons (z:=z) p s)
    rintro ⟨a,c⟩
    let v := nativeHochPureTensor31 (L:=N) s c
    let q := nativeHochPureTensor31 (L:=N) (.cons (z:=z) p s) (a,c)
    let H := nativeKellerBarSideFacePrepend21 N (z:=z) p J
    change (nativeKellerBarSideFacePrepend21 N (z:=z) p (nativeKellerBarSideFaceNeg21 N J)).linear q =
      -(H.linear q)
    calc
      _ = a ⊗ₜ[k] (-(J.linear v)) :=
        nativeKellerBarSideFacePrepend_pure21 N (z:=z) (nativeKellerBarSideFaceNeg21 N J) a c
      _ = -(a ⊗ₜ[k] J.linear v) :=
        map_neg (TensorProduct.mk k ((N.hom y z).X p) (nativeHochTensor31 N J.target) a) (J.linear v)
      _ = _ := congrArg Neg.neg (nativeKellerBarSideFacePrepend_pure21 N (z:=z) J a c).symm
  exact nativeKellerBarSideFace_sameTarget21 N h

theorem nativeKellerBarSideFace_twistPred21 {V : Type*} [AddCommGroup V] (d : ℤ) (z : V) :
    twist (d-1) z = -twist d z := by
  calc
    _ = -twist ((d-1)+1) z := by rw [twist_succ,neg_neg]
    _ = _ := congrArg (fun e : ℤ => -twist e z) (sub_add_cancel d 1)

private theorem nativeKellerBarSideMergeHead_phase21 (N : Table.{u,max u v,w} k S)
    {x a₀ a₁ a₂ : S} (s : NativeHochShape31 S x a₀) (d p j : ℤ) :
    nativeKellerBarSideMergeHead21 N (a₁:=a₁) (a₂:=a₂) s (d-1) p j =
    nativeKellerBarSideFaceNeg21 N (nativeKellerBarSideMergeHead21 N (a₁:=a₁) (a₂:=a₂) s d p j) := by
  have h : (nativeKellerBarSideMergeHead21 N (a₁:=a₁) (a₂:=a₂) s (d-1) p j).linear =
      -(nativeKellerBarSideMergeHead21 N (a₁:=a₁) (a₂:=a₂) s d p j).linear := by
    apply nativeHochTensor_ext31 (L:=N) (.cons (z:=a₂) p (.cons (z:=a₁) j s))
    rintro ⟨a,b,c⟩
    let v := nativeHochPureTensor31 (L:=N) s c
    let q := nativeHochPureTensor31 (L:=N) (.cons (z:=a₂) p (.cons (z:=a₁) j s)) (a,(b,c))
    let m : (N.hom a₀ a₂).X (p+j) := N.m (rfl : p+j=p+j) a b
    let H := nativeKellerBarSideMergeHead21 N (a₁:=a₁) (a₂:=a₂) s d p j
    change (nativeKellerBarSideMergeHead21 N (a₁:=a₁) (a₂:=a₂) s (d-1) p j).linear q =
      -(H.linear q)
    have e : (d-1)+(p-1)=d+(p-1)-1 := by omega
    have ht : twist ((d-1)+(p-1)) m = -twist (d+(p-1)) m :=
      (congrArg (fun i : ℤ => twist i m) e).trans
        (nativeKellerBarSideFace_twistPred21 (d+(p-1)) m)
    calc
      _ = twist ((d-1)+(p-1)) m ⊗ₜ[k] v :=
        nativeKellerBarSideMergeHead_pure21 N (a₂:=a₂) s (d-1) a b c
      _ = (-twist (d+(p-1)) m) ⊗ₜ[k] v :=
        congrArg (fun t : (N.hom a₀ a₂).X (p+j) => t ⊗ₜ[k] v) ht
      _ = -(twist (d+(p-1)) m ⊗ₜ[k] v) :=
        map_neg ((TensorProduct.mk k ((N.hom a₀ a₂).X (p+j)) (nativeHochTensor31 N s)).flip v)
          (twist (d+(p-1)) m)
      _ = _ := congrArg Neg.neg (nativeKellerBarSideMergeHead_pure21 N (a₂:=a₂) s d a b c).symm
  exact nativeKellerBarSideFace_sameTarget21 N h

private theorem nativeKellerBarSideLeadingPair_phase21 (N : Table.{u,max u v,w} k S)
    {x y z : S} (s : NativeHochShape31 S x y) (d p : ℤ) :
    nativeKellerBarSideLeadingPair21 N (z:=z) s (d-1) p =
      (nativeKellerBarSideLeadingPair21 N (z:=z) s d p).map (nativeKellerBarSideFaceNeg21 N) := by
  exact NativeHochShape31.rec
    (motive:=fun _ t => nativeKellerBarSideLeadingPair21 N (z:=z) t (d-1) p =
      (nativeKellerBarSideLeadingPair21 N (z:=z) t d p).map (nativeKellerBarSideFaceNeg21 N))
    rfl
    (fun {_ a₁} j t _ => congrArg (fun J => [J])
      (nativeKellerBarSideMergeHead_phase21 N (a₁:=a₁) (a₂:=z) t d p j)) s

theorem nativeKellerBarSideMergeFaces_phase21 (N : Table.{u,max u v,w} k S) {x y : S}
    (s : NativeHochShape31 S x y) : ∀ d : ℤ,
    nativeKellerBarSideMergeFaces21 N s (d-1) =
      (nativeKellerBarSideMergeFaces21 N s d).map (nativeKellerBarSideFaceNeg21 N) := by
  induction s with
  | nil =>
    intro d
    rfl
  | @cons y z p s ih =>
    intro d
    simp only [nativeKellerBarSideMergeFaces_cons21, List.map_append]
    rw [nativeKellerBarSideLeadingPair_phase21, show (d-1)+(p-1)=(d+(p-1))-1 by omega, ih]
    simp only [List.map_map]
    exact congrArg (fun f =>
      (nativeKellerBarSideLeadingPair21 N (z:=z) s d p).map (nativeKellerBarSideFaceNeg21 N) ++
        (nativeKellerBarSideMergeFaces21 N s (d+(p-1))).map f)
      (funext (nativeKellerBarSideFacePrepend_neg21 N (z:=z) p))

theorem nativeKellerBarSideMergeFaces_prependExterior21
    (N : Table.{u,max u v,w} k S) {x y z : S} (s : NativeHochShape31 S x y) (p : ℤ) :
    nativeKellerBarSideMergeFaces21 N (.cons (z:=z) p s) 0 =
      nativeKellerBarSideLeadingPair21 N (z:=z) s 0 p ++
        (nativeKellerBarSideMergeFaces21 N s p).map (fun J =>
          nativeKellerBarSideFaceNeg21 N (nativeKellerBarSideFacePrepend21 N (z:=z) p J)) := by
  rw [nativeKellerBarSideMergeFaces_cons21, zero_add, nativeKellerBarSideMergeFaces_phase21, List.map_map]
  exact congrArg (fun f =>
    nativeKellerBarSideLeadingPair21 N (z:=z) s 0 p ++ (nativeKellerBarSideMergeFaces21 N s p).map f)
    (funext (nativeKellerBarSideFacePrepend_neg21 N (z:=z) p))

#print axioms nativeKellerBarSideFaceNeg21
#print axioms nativeKellerBarSideFacePrepend_neg21
#print axioms nativeKellerBarSideFace_twistPred21
#print axioms nativeKellerBarSideMergeFaces_phase21
#print axioms nativeKellerBarSideMergeFaces_prependExterior21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
