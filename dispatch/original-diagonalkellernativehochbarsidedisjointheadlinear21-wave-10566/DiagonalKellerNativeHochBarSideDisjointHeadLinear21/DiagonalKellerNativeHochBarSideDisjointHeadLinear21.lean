import HigherReconstruction.DiagonalKellerNativeHochBarSideAddPhase21

/-! The earlier merge and a disjoint tail face on the same original
side tensor. The suffix map is not treated as a word or a basis element.
After merging the first two letters, the preceding suspended degree
rises by one, so the genuine suffix occurrence changes sign. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}

private theorem nativeKellerBarSideMergeHead_tmulTail21
    (N : Table.{u,max u v,w} k S) {x a₀ a₁ a₂ : S}
    (s : NativeHochShape31 S x a₀) (d : ℤ) {p q : ℤ}
    (a : (N.hom a₁ a₂).X p) (b : (N.hom a₀ a₁).X q) (t : nativeHochTensor31 N s) :
    (nativeKellerBarSideMergeHead21 N (a₁:=a₁) (a₂:=a₂) s d p q).linear
      (a ⊗ₜ[k] (b ⊗ₜ[k] t)) =
      nativeKellerBarSlotMerge21 N (a₀:=a₀) (a₁:=a₁) (a₂:=a₂) d p q
        (a ⊗ₜ[k] b) ⊗ₜ[k] t := by
  change ((TensorProduct.map
      (nativeKellerBarSlotMerge21 N (a₀:=a₀) (a₁:=a₁) (a₂:=a₂) d p q)
      (LinearMap.id : nativeHochTensor31 N s →ₗ[k] nativeHochTensor31 N s)).comp
    (TensorProduct.assoc k ((N.hom a₁ a₂).X p) ((N.hom a₀ a₁).X q)
      (nativeHochTensor31 N s)).symm.toLinearMap) (a ⊗ₜ[k] (b ⊗ₜ[k] t)) = _
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.assoc_symm_tmul,
    TensorProduct.map_tmul,LinearMap.id_apply]

theorem nativeKellerBarSideMergeHead_disjointTail21
    (N : Table.{u,max u v,w} k S) {x a₀ a₁ a₂ : S}
    {s : NativeHochShape31 S x a₀} (C : NativeKellerBarSideFace21 N s) (d p q : ℤ) :
    let H := nativeKellerBarSideMergeHead21 N (a₁:=a₁) (a₂:=a₂) s d p q
    let B := nativeKellerBarSideFacePrepend21 N (z:=a₂) p
      (nativeKellerBarSideFacePrepend21 N (z:=a₁) q C)
    let H' := nativeKellerBarSideMergeHead21 N (a₁:=a₁) (a₂:=a₂) C.target d p q
    let B' := nativeKellerBarSideFacePrepend21 N (z:=a₂) (p+q)
      (nativeKellerBarSideFaceTwist21 N 1 C)
    let W := nativeHochTensor31 N (NativeHochShape31.cons (z:=a₂) p
      (NativeHochShape31.cons (z:=a₁) q s))
    let V := nativeHochTensor31 N (NativeHochShape31.cons (z:=a₂) (p+q) C.target)
    let leftPath : W →ₗ[k] V := B'.linear.comp H.linear
    let rightPath : W →ₗ[k] V := H'.linear.comp B.linear
    leftPath = -rightPath := by
  intro H B H' B' W V leftPath rightPath
  let A := (N.hom a₁ a₂).X p
  let Q := (N.hom a₀ a₁).X q
  let D := (N.hom a₀ a₂).X (p+q)
  let X := nativeHochTensor31 N s
  let Y := nativeHochTensor31 N C.target
  let μ := nativeKellerBarSlotMerge21 N (a₀:=a₀) (a₁:=a₁) (a₂:=a₂) d p q
  let Z₀ : A ⊗[k] (Q ⊗[k] X) →ₗ[k] D ⊗[k] Y := leftPath
  let Z₁ : A ⊗[k] (Q ⊗[k] X) →ₗ[k] D ⊗[k] Y := rightPath
  change Z₀ = -Z₁
  apply TensorProduct.ext'
  intro a w
  let put := TensorProduct.mk k A (Q ⊗[k] X) a
  have h : Z₀.comp put = -(Z₁.comp put) := by
    apply TensorProduct.ext'
    intro b t
    let c : D := μ (a ⊗ₜ[k] b)
    let v : Y := C.linear t
    let f := (nativeKellerBarSideFaceTwist21 N 1 C).linear
    have hH : H.linear (a ⊗ₜ[k] (b ⊗ₜ[k] t))=c ⊗ₜ[k] t :=
      nativeKellerBarSideMergeHead_tmulTail21 N s d a b t
    have hB : B.linear (a ⊗ₜ[k] (b ⊗ₜ[k] t))=a ⊗ₜ[k] (b ⊗ₜ[k] v) := by
      change (TensorProduct.map (LinearMap.id : A →ₗ[k] A)
        (TensorProduct.map (LinearMap.id : Q →ₗ[k] Q) C.linear))
        (a ⊗ₜ[k] (b ⊗ₜ[k] t)) = a ⊗ₜ[k] (b ⊗ₜ[k] C.linear t)
      simp only [TensorProduct.map_tmul,LinearMap.id_apply]
    have hH' : H'.linear (a ⊗ₜ[k] (b ⊗ₜ[k] v))=c ⊗ₜ[k] v :=
      nativeKellerBarSideMergeHead_tmulTail21 N C.target d a b v
    have hB' : B'.linear (c ⊗ₜ[k] t)=c ⊗ₜ[k] f t := by
      change (TensorProduct.map (LinearMap.id : D →ₗ[k] D) f) (c ⊗ₜ[k] t)=_
      simp only [TensorProduct.map_tmul,LinearMap.id_apply]
    have hSign : f t = -v := by
      change (twist (1:ℤ) C.linear) t= -(C.linear t)
      simp only [twist,if_neg (show (1:ℤ)%2≠0 by decide),LinearMap.neg_apply]
    change (B'.linear (H.linear (a ⊗ₜ[k] (b ⊗ₜ[k] t))) : D ⊗[k] Y)=
      -(H'.linear (B.linear (a ⊗ₜ[k] (b ⊗ₜ[k] t))) : D ⊗[k] Y)
    calc
      _ = c ⊗ₜ[k] f t := (congrArg B'.linear hH).trans hB'
      _ = c ⊗ₜ[k] (-v) := congrArg (fun y : Y => c ⊗ₜ[k] y) hSign
      _ = -(c ⊗ₜ[k] v) := by rw [TensorProduct.tmul_neg]
      _ = _ := congrArg (fun z : D ⊗[k] Y => -z) ((congrArg H'.linear hB).trans hH').symm
  exact LinearMap.congr_fun h w

theorem nativeKellerSidePairFace_disjointHeadTailPhase21
    (N : Table.{u,max u v,w} k S) {x a₀ a₂ : S} {s : NativeHochShape31 S x a₀}
    (J : NativeKellerSidePairSite21 s) (d p q : ℤ) :
    let φ := d+(p-1)+(q-1)
    let C := nativeKellerSidePairFace21 N J φ
    nativeKellerSidePairFace21 N (NativeKellerSidePairSite21.tail (z:=a₂) (p+q) J) d =
      nativeKellerBarSideFacePrepend21 N (z:=a₂) (p+q)
        (nativeKellerBarSideFaceTwist21 N 1 C) := by
  intro φ C
  have e : d+(p+q-1)=1+φ := by
    dsimp only [φ]
    omega
  have h : nativeKellerSidePairFace21 N J (d+(p+q-1))=nativeKellerBarSideFaceTwist21 N 1 C :=
    (congrArg (nativeKellerSidePairFace21 N J) e).trans (nativeKellerSidePairFace_addPhase21 N J 1 φ)
  exact congrArg (nativeKellerBarSideFacePrepend21 N (z:=a₂) (p+q)) h

#print axioms nativeKellerBarSideMergeHead_disjointTail21
#print axioms nativeKellerSidePairFace_disjointHeadTailPhase21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
