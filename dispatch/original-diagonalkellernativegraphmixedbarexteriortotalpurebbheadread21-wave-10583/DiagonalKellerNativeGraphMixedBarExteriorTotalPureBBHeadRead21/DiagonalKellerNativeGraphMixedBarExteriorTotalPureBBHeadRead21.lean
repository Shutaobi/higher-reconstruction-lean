import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftSeamLeibnizSuccessor21

/-! Two pure B faces of the native exterior Total. Both exterior
arrows, the A block and the original P_F value stay fixed. The
right head reader changes only the literal degree of the next B
letter, allowing the final associator transport. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem nativeKellerMixedInternalFromB_tmul21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (B : NativeKellerBarSideFace21 M I.bSuffix)
    (v : nativeHochTensor31 L I.aPrefix)
    (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (w : nativeHochTensor31 M I.bSuffix) :
    (nativeKellerMixedInternalFaceFromB21 F I B).linear (v ⊗ₜ[k] (z ⊗ₜ[k] w)) =
      v ⊗ₜ[k] (z ⊗ₜ[k] B.linear w) := by
  let idA : nativeHochTensor31 L I.aPrefix →ₗ[k] nativeHochTensor31 L I.aPrefix := LinearMap.id
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let idP : P →ₗ[k] P := LinearMap.id
  exact (TensorProduct.map_tmul idA (TensorProduct.map idP B.linear) v (z ⊗ₜ[k] w)).trans
    (congrArg (fun t => v ⊗ₜ[k] t) (TensorProduct.map_tmul idP B.linear z w))

theorem nativeKellerMixedBarExteriorTotalInsideBB_pair_read21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (B : NativeKellerBarSideFace21 M i.inner.bSuffix) (C : NativeKellerBarSideFace21 M B.target)
    (o : (L.hom i.leftEnd a).X i.leftDegree)
    (v : nativeHochTensor31 L i.inner.aPrefix)
    (z : (M.hom i.inner.cutB (F.obj i.inner.cutA)).X i.inner.middleDegree)
    (w : nativeHochTensor31 M i.inner.bSuffix)
    (y : (M.hom b i.rightEnd).X i.rightDegree) :
    let U := nativeKellerMixedInternalFaceFromB21 F i.inner B
    let V := nativeKellerMixedInternalFaceFromB21 F U.target C
    let f := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let g := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f.target V
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b g
      (f.linear (o ⊗ₜ[k] ((v ⊗ₜ[k] (z ⊗ₜ[k] w)) ⊗ₜ[k] y))) =
      nativeKellerMixedBarExteriorTotalRead21 F a b ((n+1)+1) V.target i.leftDegree i.rightDegree
        (o ⊗ₜ[k] ((v ⊗ₜ[k] (z ⊗ₜ[k] C.linear (B.linear w))) ⊗ₜ[k] y)) := by
  intro U V f g
  have hU : U.linear (v ⊗ₜ[k] (z ⊗ₜ[k] w))=v ⊗ₜ[k] (z ⊗ₜ[k] B.linear w) :=
    nativeKellerMixedInternalFromB_tmul21 F i.inner B v z w
  have hV : V.linear (v ⊗ₜ[k] (z ⊗ₜ[k] B.linear w))=v ⊗ₜ[k] (z ⊗ₜ[k] C.linear (B.linear w)) :=
    nativeKellerMixedInternalFromB_tmul21 F U.target C v z (B.linear w)
  exact (nativeKellerMixedBarExteriorTotalInsidePair_pureRead21 F a b n i U V o (v ⊗ₜ[k] (z ⊗ₜ[k] w)) y).trans
    (congrArg (fun q : NativeGraphKellerCellInput21 F V.target =>
      nativeKellerMixedBarExteriorTotalRead21 F a b ((n+1)+1) V.target i.leftDegree i.rightDegree
        (o ⊗ₜ[k] (q ⊗ₜ[k] y))) ((congrArg V.linear hU).trans hV))

def nativeKellerMixedBarExteriorBHeadScalarRead21 {c a₁ : S} {b₀ b₁ b₂ : T}
    (v : NativeHochShape31 S c a₁) (u : NativeHochShape31 T b₀ b₁) (N j m r d : ℤ)
    (o : (L.hom a₁ a).X j) (A : nativeHochTensor31 L v)
    (z : (M.hom b₂ (F.obj c)).X m) (W : nativeHochTensor31 M u) (y : (M.hom b b₀).X r) :
    (M.hom b₁ b₂).X d →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b N :=
  let J : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,v,m,.cons (z:=b₂) d u⟩
  let C := (M.hom b₁ b₂).X d
  let B := nativeHochTensor31 M u
  let A₀ := nativeHochTensor31 L v
  let P := (M.hom b₂ (F.obj c)).X m
  let E := NativeGraphKellerCellInput21 F J
  let O := (L.hom a₁ a).X j
  let R := (M.hom b b₀).X r
  let putHead : C →ₗ[k] (C ⊗[k] B) := (TensorProduct.mk k C B).flip W
  let putMiddle : C ⊗[k] B →ₗ[k] P ⊗[k] (C ⊗[k] B) := TensorProduct.mk k P (C ⊗[k] B) z
  let putA : P ⊗[k] (C ⊗[k] B) →ₗ[k] E := TensorProduct.mk k A₀ (P ⊗[k] (C ⊗[k] B)) A
  let putOutside := (TensorProduct.mk k O (E ⊗[k] R) o).comp ((TensorProduct.mk k E R).flip y)
  (nativeKellerMixedBarExteriorTotalRead21 F a b N J j r).comp
    (putOutside.comp (putA.comp (putMiddle.comp putHead)))

theorem nativeKellerMixedBarExteriorBHeadScalarRead_mergeDegree21 {c a₁ : S} {b₀ b₁ b₂ b₃ : T}
    (v : NativeHochShape31 S c a₁) (u : NativeHochShape31 T b₀ b₁) (N j m r α : ℤ)
    {p q d : ℤ} (e : p+q=d) (o : (L.hom a₁ a).X j) (A : nativeHochTensor31 L v)
    (z : (M.hom b₃ (F.obj c)).X m) (W : nativeHochTensor31 M u) (y : (M.hom b b₀).X r)
    (x₀ : (M.hom b₂ b₃).X p) (x₁ : (M.hom b₁ b₂).X q) :
    nativeKellerMixedBarExteriorBHeadScalarRead21 F a b v u N j m r (p+q) o A z W y
      (twist α (M.m (rfl : p+q=p+q) x₀ x₁)) =
    nativeKellerMixedBarExteriorBHeadScalarRead21 F a b v u N j m r d o A z W y
      (twist α (M.m e x₀ x₁)) := by
  cases e
  rfl

#print axioms nativeKellerMixedBarExteriorTotalInsideBB_pair_read21
#print axioms nativeKellerMixedBarExteriorBHeadScalarRead21
#print axioms nativeKellerMixedBarExteriorBHeadScalarRead_mergeDegree21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
