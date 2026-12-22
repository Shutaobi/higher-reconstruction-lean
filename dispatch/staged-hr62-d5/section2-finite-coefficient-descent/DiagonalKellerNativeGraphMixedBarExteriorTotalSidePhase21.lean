import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalFaces21
import HigherReconstruction.DiagonalKellerNativeHochBarSideAddPhase21

/-! Read the actual placed side rows of TotalD at their original
external-left degree. The direct side rosters start at j on A and
j+(deg A+m) on B; these are exactly the already defined TotalFaces,
not a separate total differential. List comparison preserves order
and repeated occurrences. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorTotalSideARead21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (J : NativeKellerBarSideFace21 L i.inner.aPrefix) :
    NativeKellerMixedBarGradedExteriorCell21 F a b n i →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b (n+1) :=
  let f := nativeKellerMixedInternalFaceFromA21 F i.inner J
  (nativeKellerMixedBarExteriorTotalRead21 F a b (n+1) f.target i.leftDegree i.rightDegree).comp
    (nativeKellerMixedBarExteriorCarryInside21 F a b i.inner f i.leftDegree i.rightDegree)

def nativeKellerMixedBarExteriorTotalSideBRead21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (J : NativeKellerBarSideFace21 M i.inner.bSuffix) :
    NativeKellerMixedBarGradedExteriorCell21 F a b n i →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b (n+1) :=
  let f := nativeKellerMixedInternalFaceFromB21 F i.inner J
  (nativeKellerMixedBarExteriorTotalRead21 F a b (n+1) f.target i.leftDegree i.rightDegree).comp
    (nativeKellerMixedBarExteriorCarryInside21 F a b i.inner f i.leftDegree i.rightDegree)

theorem nativeKellerMixedBarExteriorTotalSideARead_phase21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (J : NativeKellerBarSideFace21 L i.inner.aPrefix) :
    nativeKellerMixedBarExteriorTotalSideARead21 F a b n i (nativeKellerBarSideFaceTwist21 L i.leftDegree J) =
      nativeKellerMixedBarExteriorTotalFaceRead21 F a b
        (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromA21 F i.inner J)) := by
  let f := nativeKellerMixedInternalFaceFromA21 F i.inner J
  let g := nativeKellerMixedInternalFaceFromA21 F i.inner (nativeKellerBarSideFaceTwist21 L i.leftDegree J)
  let j := i.leftDegree
  let idO : (L.hom i.leftEnd a).X i.leftDegree →ₗ[k] (L.hom i.leftEnd a).X i.leftDegree := LinearMap.id
  let idR : (M.hom b i.rightEnd).X i.rightDegree →ₗ[k] (M.hom b i.rightEnd).X i.rightDegree := LinearMap.id
  let P := (M.hom i.inner.cutB (F.obj i.inner.cutA)).X i.inner.middleDegree ⊗[k] nativeHochTensor31 M i.inner.bSuffix
  let idP : P →ₗ[k] P := LinearMap.id
  have h : nativeKellerMixedBarExteriorCarryInside21 F a b i.inner g i.leftDegree i.rightDegree =
      twist j (nativeKellerMixedBarExteriorCarryInside21 F a b i.inner f i.leftDegree i.rightDegree) := by
    change TensorProduct.map idO (TensorProduct.map (TensorProduct.map (twist j J.linear) idP) idR) =
      twist j (TensorProduct.map idO (TensorProduct.map (TensorProduct.map J.linear idP) idR))
    rw [nativeKellerBarTensorMap_twistLeft21 j J.linear idP,
      nativeKellerBarTensorMap_twistLeft21 j (TensorProduct.map J.linear idP) idR,
      nativeKellerBarTensorMap_twistRight21 j idO (TensorProduct.map (TensorProduct.map J.linear idP) idR)]
  let read := nativeKellerMixedBarExteriorTotalRead21 F a b (n+1) f.target i.leftDegree i.rightDegree
  exact (congrArg (fun d => read.comp d) h).trans
    (nativeKellerMixedBarExteriorTotalInteriorRead21 F a b n i f).symm

theorem nativeKellerMixedBarExteriorTotalSideBRead_phase21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (J : NativeKellerBarSideFace21 M i.inner.bSuffix) :
    nativeKellerMixedBarExteriorTotalSideBRead21 F a b n i (nativeKellerBarSideFaceTwist21 M i.leftDegree J) =
      nativeKellerMixedBarExteriorTotalFaceRead21 F a b
        (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromB21 F i.inner J)) := by
  let f := nativeKellerMixedInternalFaceFromB21 F i.inner J
  let g := nativeKellerMixedInternalFaceFromB21 F i.inner (nativeKellerBarSideFaceTwist21 M i.leftDegree J)
  let j := i.leftDegree
  let idO : (L.hom i.leftEnd a).X i.leftDegree →ₗ[k] (L.hom i.leftEnd a).X i.leftDegree := LinearMap.id
  let idR : (M.hom b i.rightEnd).X i.rightDegree →ₗ[k] (M.hom b i.rightEnd).X i.rightDegree := LinearMap.id
  let idA : nativeHochTensor31 L i.inner.aPrefix →ₗ[k] nativeHochTensor31 L i.inner.aPrefix := LinearMap.id
  let P := (M.hom i.inner.cutB (F.obj i.inner.cutA)).X i.inner.middleDegree
  let idP : P →ₗ[k] P := LinearMap.id
  have h : nativeKellerMixedBarExteriorCarryInside21 F a b i.inner g i.leftDegree i.rightDegree =
      twist j (nativeKellerMixedBarExteriorCarryInside21 F a b i.inner f i.leftDegree i.rightDegree) := by
    change TensorProduct.map idO
      (TensorProduct.map (TensorProduct.map idA (TensorProduct.map idP (twist j J.linear))) idR) =
      twist j (TensorProduct.map idO (TensorProduct.map (TensorProduct.map idA (TensorProduct.map idP J.linear)) idR))
    rw [nativeKellerBarTensorMap_twistRight21 j idP J.linear,
      nativeKellerBarTensorMap_twistRight21 j idA (TensorProduct.map idP J.linear),
      nativeKellerBarTensorMap_twistLeft21 j (TensorProduct.map idA (TensorProduct.map idP J.linear)) idR,
      nativeKellerBarTensorMap_twistRight21 j idO (TensorProduct.map (TensorProduct.map idA (TensorProduct.map idP J.linear)) idR)]
  let read := nativeKellerMixedBarExteriorTotalRead21 F a b (n+1) f.target i.leftDegree i.rightDegree
  exact (congrArg (fun d => read.comp d) h).trans
    (nativeKellerMixedBarExteriorTotalInteriorRead21 F a b n i f).symm

theorem nativeKellerMixedBarExteriorTotalAMergeReads_phase21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    (nativeKellerBarSideMergeFaces21 L i.inner.aPrefix (i.leftDegree+0)).map
        (nativeKellerMixedBarExteriorTotalSideARead21 F a b n i) =
      (nativeKellerBarSideMergeFaces21 L i.inner.aPrefix 0).map (fun J =>
        nativeKellerMixedBarExteriorTotalFaceRead21 F a b
          (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromA21 F i.inner J))) := by
  rw [nativeKellerBarSideMergeFaces_addPhase21,List.map_map]
  exact congrArg (fun f => (nativeKellerBarSideMergeFaces21 L i.inner.aPrefix 0).map f)
    (funext (nativeKellerMixedBarExteriorTotalSideARead_phase21 F a b n i))

theorem nativeKellerMixedBarExteriorTotalAUnaryReads_phase21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    (nativeKellerBarSideUnaryFaces21 L i.inner.aPrefix (i.leftDegree+0)).map
        (nativeKellerMixedBarExteriorTotalSideARead21 F a b n i) =
      (nativeKellerBarSideUnaryFaces21 L i.inner.aPrefix 0).map (fun J =>
        nativeKellerMixedBarExteriorTotalFaceRead21 F a b
          (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromA21 F i.inner J))) := by
  rw [nativeKellerBarSideUnaryFaces_addPhase21,List.map_map]
  exact congrArg (fun f => (nativeKellerBarSideUnaryFaces21 L i.inner.aPrefix 0).map f)
    (funext (nativeKellerMixedBarExteriorTotalSideARead_phase21 F a b n i))

theorem nativeKellerMixedBarExteriorTotalBMergeReads_phase21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    let d := nativeHochDeg31 i.inner.aPrefix+i.inner.middleDegree
    (nativeKellerBarSideMergeFaces21 M i.inner.bSuffix (i.leftDegree+d)).map
        (nativeKellerMixedBarExteriorTotalSideBRead21 F a b n i) =
      (nativeKellerBarSideMergeFaces21 M i.inner.bSuffix d).map (fun J =>
        nativeKellerMixedBarExteriorTotalFaceRead21 F a b
          (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromB21 F i.inner J))) := by
  intro d
  rw [nativeKellerBarSideMergeFaces_addPhase21,List.map_map]
  exact congrArg (fun f => (nativeKellerBarSideMergeFaces21 M i.inner.bSuffix d).map f)
    (funext (nativeKellerMixedBarExteriorTotalSideBRead_phase21 F a b n i))

theorem nativeKellerMixedBarExteriorTotalBUnaryReads_phase21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    let d := nativeHochDeg31 i.inner.aPrefix+i.inner.middleDegree
    (nativeKellerBarSideUnaryFaces21 M i.inner.bSuffix (i.leftDegree+d)).map
        (nativeKellerMixedBarExteriorTotalSideBRead21 F a b n i) =
      (nativeKellerBarSideUnaryFaces21 M i.inner.bSuffix d).map (fun J =>
        nativeKellerMixedBarExteriorTotalFaceRead21 F a b
          (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromB21 F i.inner J))) := by
  intro d
  rw [nativeKellerBarSideUnaryFaces_addPhase21,List.map_map]
  exact congrArg (fun f => (nativeKellerBarSideUnaryFaces21 M i.inner.bSuffix d).map f)
    (funext (nativeKellerMixedBarExteriorTotalSideBRead_phase21 F a b n i))

#print axioms nativeKellerMixedBarExteriorTotalSideARead_phase21
#print axioms nativeKellerMixedBarExteriorTotalSideBRead_phase21
#print axioms nativeKellerMixedBarExteriorTotalAMergeReads_phase21
#print axioms nativeKellerMixedBarExteriorTotalAUnaryReads_phase21
#print axioms nativeKellerMixedBarExteriorTotalBMergeReads_phase21
#print axioms nativeKellerMixedBarExteriorTotalBUnaryReads_phase21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
