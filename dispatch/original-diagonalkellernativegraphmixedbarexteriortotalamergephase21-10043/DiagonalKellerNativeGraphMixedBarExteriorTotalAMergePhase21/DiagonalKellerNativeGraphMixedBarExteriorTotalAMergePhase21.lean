import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeHochBarSideAddPhase21

/-! Exact phase identification of the original A-merge faces.
This is equality of the actual dependent graded face records, not
merely equality after choosing a coefficient reader. Both sides
retain the target, order and occurrence multiplicities of TotalD. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalAPhase_tensor21 {O : Type*} {A : Type*} {A' : Type*} {P : Type*} {R : Type*}
    [AddCommGroup O] [Module k O] [AddCommGroup A] [Module k A] [AddCommGroup A'] [Module k A']
    [AddCommGroup P] [Module k P] [AddCommGroup R] [Module k R]
    (e : ℤ) (o : O →ₗ[k] O) (f : A →ₗ[k] A') (p : P →ₗ[k] P) (r : R →ₗ[k] R) :
    TensorProduct.map o (TensorProduct.map (TensorProduct.map (twist e f) p) r) =
      twist e (TensorProduct.map o (TensorProduct.map (TensorProduct.map f p) r)) := by
  rw [nativeKellerBarTensorMap_twistLeft21 e f p,
    nativeKellerBarTensorMap_twistLeft21 e (TensorProduct.map f p) r,
    nativeKellerBarTensorMap_twistRight21 e o (TensorProduct.map (TensorProduct.map f p) r)]

def nativeKellerMixedBarExteriorTotalAFacePhase21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (A : NativeKellerBarSideFace21 L i.inner.aPrefix) :
    NativeKellerMixedBarExteriorTotalFace21 F a b n i where
  target := (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    (nativeKellerMixedInternalFaceFromA21 F i.inner A)).target
  linear := nativeKellerMixedBarExteriorAFace21 F a b i.inner i.leftDegree i.rightDegree A

theorem nativeKellerMixedBarExteriorTotalAFacePhase_twist21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (A : NativeKellerBarSideFace21 L i.inner.aPrefix) :
    nativeKellerMixedBarExteriorTotalAFacePhase21 F a b n i (nativeKellerBarSideFaceTwist21 L i.leftDegree A) =
      nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromA21 F i.inner A) := by
  let f := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromA21 F i.inner A)
  let idO : (L.hom i.leftEnd a).X i.leftDegree →ₗ[k] (L.hom i.leftEnd a).X i.leftDegree := LinearMap.id
  let idR : (M.hom b i.rightEnd).X i.rightDegree →ₗ[k] (M.hom b i.rightEnd).X i.rightDegree := LinearMap.id
  let P := (M.hom i.inner.cutB (F.obj i.inner.cutA)).X i.inner.middleDegree ⊗[k] nativeHochTensor31 M i.inner.bSuffix
  let idP : P →ₗ[k] P := LinearMap.id
  let m₀ : NativeKellerMixedBarGradedExteriorCell21 F a b n i →ₗ[k]
      NativeKellerMixedBarGradedExteriorCell21 F a b (n+1) f.target :=
    TensorProduct.map idO (TensorProduct.map (TensorProduct.map (twist i.leftDegree A.linear) idP) idR)
  let m₁ : NativeKellerMixedBarGradedExteriorCell21 F a b n i →ₗ[k]
      NativeKellerMixedBarGradedExteriorCell21 F a b (n+1) f.target :=
    twist i.leftDegree (TensorProduct.map idO (TensorProduct.map (TensorProduct.map A.linear idP) idR))
  have h : m₀=m₁ := totalAPhase_tensor21 i.leftDegree idO A.linear idP idR
  change (⟨f.target,m₀⟩ : NativeKellerMixedBarExteriorTotalFace21 F a b n i) = ⟨f.target,m₁⟩
  exact congrArg (fun m => (⟨f.target,m⟩ : NativeKellerMixedBarExteriorTotalFace21 F a b n i)) h

theorem nativeKellerMixedBarExteriorTotalAMergeFaces_phase21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    (nativeKellerBarSideMergeFaces21 L i.inner.aPrefix i.leftDegree).map
        (nativeKellerMixedBarExteriorTotalAFacePhase21 F a b n i) =
      (nativeKellerBarSideMergeFaces21 L i.inner.aPrefix 0).map (fun A =>
        nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
          (nativeKellerMixedInternalFaceFromA21 F i.inner A)) := by
  have h := nativeKellerBarSideMergeFaces_addPhase21 L i.inner.aPrefix i.leftDegree 0
  rw [add_zero] at h
  rw [h,List.map_map]
  exact congrArg (fun f => (nativeKellerBarSideMergeFaces21 L i.inner.aPrefix 0).map f)
    (funext (nativeKellerMixedBarExteriorTotalAFacePhase_twist21 F a b n i))

#print axioms nativeKellerMixedBarExteriorTotalAFacePhase_twist21
#print axioms nativeKellerMixedBarExteriorTotalAMergeFaces_phase21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
