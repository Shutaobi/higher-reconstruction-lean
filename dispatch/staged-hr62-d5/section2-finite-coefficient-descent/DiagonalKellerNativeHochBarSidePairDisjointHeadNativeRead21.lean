import HigherReconstruction.DiagonalKellerNativeHochBarSideDisjointHeadLinear21

/-! The signed comparison expressed on the true two successor
sites. Its output records the actual dependent native shape and
tensor. The +1 phase bridge is applied to the selected tail site,
not just to an unrelated map on an isomorphic tensor module. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe u v w
variable {k : Type u} [Field k] {S : Type w}

abbrev NativeKellerSideTensorPack21 (N : Table.{u,max u v,w} k S) (x y : S) :=
  Σ Q : NativeHochShape31 S x y, (nativeHochTensor31 N Q : Type (max u v))

def nativeKellerSideTensorPackNeg21 (N : Table.{u,max u v,w} k S) {x y : S}
    (P : NativeKellerSideTensorPack21 N x y) : NativeKellerSideTensorPack21 N x y := ⟨P.1,-P.2⟩

def nativeKellerSidePairTensorDoubleRead21 (N : Table.{u,max u v,w} k S) {x y : S}
    {s : NativeHochShape31 S x y} (d : ℤ) (J : NativeKellerSidePairSite21 s)
    (K : NativeKellerSidePairSite21 (nativeKellerSidePairFace21 N J d).target)
    (z : nativeHochTensor31 N s) : NativeKellerSideTensorPack21 N x y :=
  let f := nativeKellerSidePairFace21 N J d
  let g := nativeKellerSidePairFace21 N K d
  ⟨g.target,g.linear (f.linear z)⟩

theorem nativeKellerSidePairTensorDoubleRead_disjointHead21
    (N : Table.{u,max u v,w} k S) {x a₀ a₁ a₂ : S} {s : NativeHochShape31 S x a₀}
    (J : NativeKellerSidePairSite21 s) (d p q : ℤ)
    (z : nativeHochTensor31 N (.cons (z:=a₂) p (.cons (z:=a₁) q s))) :
    let W := NativeHochShape31.cons (z:=a₂) p (.cons (z:=a₁) q s)
    let H₀ : NativeKellerSidePairSite21 W := .head s p q
    let H₁ : NativeKellerSidePairSite21 W := .tail p (.tail q J)
    let f₀ := nativeKellerSidePairFace21 N H₀ d
    let f₁ := nativeKellerSidePairFace21 N H₁ d
    let C := nativeKellerSidePairFace21 N J (d+(p-1)+(q-1))
    let K₀ : NativeKellerSidePairSite21 f₀.target := .tail (p+q) J
    let K₁ : NativeKellerSidePairSite21 f₁.target := .head C.target p q
    nativeKellerSidePairTensorDoubleRead21 N d H₀ K₀ z =
      nativeKellerSideTensorPackNeg21 N (nativeKellerSidePairTensorDoubleRead21 N d H₁ K₁ z) := by
  intro W H₀ H₁ f₀ f₁ C K₀ K₁
  let g₀ := nativeKellerSidePairFace21 N K₀ d
  let g₁ := nativeKellerSidePairFace21 N K₁ d
  let syn := nativeKellerBarSideFacePrepend21 N (z:=a₂) (p+q)
    (nativeKellerBarSideFaceTwist21 N 1 C)
  have hFace : g₀=syn := nativeKellerSidePairFace_disjointHeadTailPhase21 N (a₂:=a₂) J d p q
  let read (g : NativeKellerBarSideFace21 N f₀.target) : NativeKellerSideTensorPack21 N x a₂ :=
    ⟨g.target,g.linear (f₀.linear z)⟩
  let out := nativeKellerSidePairTensorDoubleRead21 N d H₁ K₁ z
  have hVal : (syn.linear (f₀.linear z) : nativeHochTensor31 N g₁.target) =
      -(g₁.linear (f₁.linear z)) :=
    LinearMap.congr_fun (nativeKellerBarSideMergeHead_disjointTail21 N (a₁:=a₁) (a₂:=a₂) C d p q) z
  have hPack : read syn=nativeKellerSideTensorPackNeg21 N out :=
    congrArg (fun y : nativeHochTensor31 N g₁.target =>
      (⟨g₁.target,y⟩ : NativeKellerSideTensorPack21 N x a₂)) hVal
  exact (congrArg read hFace).trans hPack

#print axioms nativeKellerSidePairTensorDoubleRead_disjointHead21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
