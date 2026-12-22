import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotal21

/-! The actual exterior total cell is tested on its literal exterior
arrows, original A/B tuple tensors and the same unsuspended P_F
element. This is tensor extensionality, not a new basis or quotient. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped TensorProduct

universe u v w t q
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)
  {V : Type q} [AddCommGroup V] [Module k V]

theorem nativeKellerMixedBarExteriorGradedCell_ext21 {n : ℤ}
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (f g : NativeKellerMixedBarGradedExteriorCell21 F a b n i →ₗ[k] V)
    (h : ∀ (o : (L.hom i.leftEnd a).X i.leftDegree)
      (A : nativeHochTuple31 L i.inner.aPrefix)
      (x : (M.hom i.inner.cutB (F.obj i.inner.cutA)).X i.inner.middleDegree)
      (B : nativeHochTuple31 M i.inner.bSuffix)
      (y : (M.hom b i.rightEnd).X i.rightDegree),
      let z := o ⊗ₜ[k] (((nativeHochPureTensor31 (L:=L) i.inner.aPrefix A) ⊗ₜ[k]
        (x ⊗ₜ[k] nativeHochPureTensor31 (L:=M) i.inner.bSuffix B)) ⊗ₜ[k] y)
      f z=g z) : f=g := by
  let O := (L.hom i.leftEnd a).X i.leftDegree
  let A := nativeHochTensor31 L i.inner.aPrefix
  let P := (M.hom i.inner.cutB (F.obj i.inner.cutA)).X i.inner.middleDegree
  let B := nativeHochTensor31 M i.inner.bSuffix
  let R := (M.hom b i.rightEnd).X i.rightDegree
  let W := A ⊗[k] (P ⊗[k] B)
  apply TensorProduct.ext'
  intro o tail
  let enterO := TensorProduct.mk k O (W ⊗[k] R) o
  have eqO : f.comp enterO=g.comp enterO := by
    apply TensorProduct.ext'
    intro z y
    let enterY := (TensorProduct.mk k W R).flip y
    have eqY : (f.comp enterO).comp enterY=(g.comp enterO).comp enterY := by
      apply TensorProduct.ext'
      intro alpha v
      let enterV := (TensorProduct.mk k A (P ⊗[k] B)).flip v
      have eqA : ((f.comp enterO).comp enterY).comp enterV=
          ((g.comp enterO).comp enterY).comp enterV := by
        apply nativeHochTensor_ext31 (L:=L) i.inner.aPrefix
        intro atup
        let enterA := TensorProduct.mk k A (P ⊗[k] B) (nativeHochPureTensor31 (L:=L) i.inner.aPrefix atup)
        have eqPB : ((f.comp enterO).comp enterY).comp enterA=
            ((g.comp enterO).comp enterY).comp enterA := by
          apply TensorProduct.ext'
          intro x zB
          let enterX := TensorProduct.mk k P B x
          have eqB : (((f.comp enterO).comp enterY).comp enterA).comp enterX=
              (((g.comp enterO).comp enterY).comp enterA).comp enterX := by
            apply nativeHochTensor_ext31 (L:=M) i.inner.bSuffix
            intro btup
            exact h o atup x btup y
          exact LinearMap.congr_fun eqB zB
        exact LinearMap.congr_fun eqPB v
      exact LinearMap.congr_fun eqA alpha
    exact LinearMap.congr_fun eqY z
  exact LinearMap.congr_fun eqO tail

#print axioms nativeKellerMixedBarExteriorGradedCell_ext21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
