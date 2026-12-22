import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeHochBarSideAddPhase21

/-! Phase identification for the actual B unary and merge subrosters
of TotalD. The exterior-left twist is moved to the original B face,
not to another differential. The dependent target record is fixed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalBPhase_tensor21 {O : Type*} {A : Type*} {P : Type*} {B : Type*} {B' : Type*} {R : Type*}
    [AddCommGroup O] [Module k O] [AddCommGroup A] [Module k A] [AddCommGroup P] [Module k P]
    [AddCommGroup B] [Module k B] [AddCommGroup B'] [Module k B'] [AddCommGroup R] [Module k R]
    (d : ℤ) (o : O →ₗ[k] O) (a₀ : A →ₗ[k] A) (p : P →ₗ[k] P) (f : B →ₗ[k] B') (r : R →ₗ[k] R) :
    TensorProduct.map o (TensorProduct.map (TensorProduct.map a₀ (TensorProduct.map p (twist d f))) r) =
      twist d (TensorProduct.map o (TensorProduct.map (TensorProduct.map a₀ (TensorProduct.map p f)) r)) := by
  rw [nativeKellerBarTensorMap_twistRight21 d p f,
    nativeKellerBarTensorMap_twistRight21 d a₀ (TensorProduct.map p f),
    nativeKellerBarTensorMap_twistLeft21 d (TensorProduct.map a₀ (TensorProduct.map p f)) r,
    nativeKellerBarTensorMap_twistRight21 d o (TensorProduct.map (TensorProduct.map a₀ (TensorProduct.map p f)) r)]

theorem nativeKellerMixedBarExteriorCarryB_twist21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j r d : ℤ) (B : NativeKellerBarSideFace21 M I.bSuffix) :
    let f := nativeKellerMixedInternalFaceFromB21 F I B
    let g := nativeKellerMixedInternalFaceFromB21 F I (nativeKellerBarSideFaceTwist21 M d B)
    nativeKellerMixedBarExteriorCarryInside21 F a b I g j r =
      twist d (nativeKellerMixedBarExteriorCarryInside21 F a b I f j r) := by
  intro f g
  let idO : (L.hom a₁ a).X j →ₗ[k] (L.hom a₁ a).X j := LinearMap.id
  let idA : nativeHochTensor31 L I.aPrefix →ₗ[k] nativeHochTensor31 L I.aPrefix := LinearMap.id
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let idP : P →ₗ[k] P := LinearMap.id
  let idR : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r := LinearMap.id
  exact totalBPhase_tensor21 d idO idA idP B.linear idR

def nativeKellerMixedBarExteriorTotalBFacePhase21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (B : NativeKellerBarSideFace21 M i.inner.bSuffix) :
    NativeKellerMixedBarExteriorTotalFace21 F a b n i where
  target := (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    (nativeKellerMixedInternalFaceFromB21 F i.inner B)).target
  linear := nativeKellerMixedBarExteriorCarryInside21 F a b i.inner
    (nativeKellerMixedInternalFaceFromB21 F i.inner B) i.leftDegree i.rightDegree

theorem nativeKellerMixedBarExteriorTotalBFacePhase_twist21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (B : NativeKellerBarSideFace21 M i.inner.bSuffix) :
    nativeKellerMixedBarExteriorTotalBFacePhase21 F a b n i (nativeKellerBarSideFaceTwist21 M i.leftDegree B) =
      nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromB21 F i.inner B) := by
  let f := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromB21 F i.inner B)
  exact congrArg (fun m => (⟨f.target,m⟩ : NativeKellerMixedBarExteriorTotalFace21 F a b n i))
    (nativeKellerMixedBarExteriorCarryB_twist21 F a b i.inner i.leftDegree i.rightDegree i.leftDegree B)

def nativeKellerMixedBarExteriorTotalBUnaryFaces21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
  (nativeKellerBarSideUnaryFaces21 M i.inner.bSuffix (nativeHochDeg31 i.inner.aPrefix+i.inner.middleDegree)).map
    (fun B => nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromB21 F i.inner B))

def nativeKellerMixedBarExteriorTotalBMergeFaces21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
  (nativeKellerBarSideMergeFaces21 M i.inner.bSuffix (nativeHochDeg31 i.inner.aPrefix+i.inner.middleDegree)).map
    (fun B => nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromB21 F i.inner B))

theorem nativeKellerMixedBarExteriorTotalBUnaryFaces_phase21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    let d := nativeHochDeg31 i.inner.aPrefix+i.inner.middleDegree
    (nativeKellerBarSideUnaryFaces21 M i.inner.bSuffix (i.leftDegree+d)).map
        (nativeKellerMixedBarExteriorTotalBFacePhase21 F a b n i) =
      nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b n i := by
  intro d
  rw [nativeKellerBarSideUnaryFaces_addPhase21 M i.inner.bSuffix i.leftDegree d,List.map_map]
  exact congrArg (fun f => (nativeKellerBarSideUnaryFaces21 M i.inner.bSuffix d).map f)
    (funext (nativeKellerMixedBarExteriorTotalBFacePhase_twist21 F a b n i))

theorem nativeKellerMixedBarExteriorTotalBMergeFaces_phase21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    let d := nativeHochDeg31 i.inner.aPrefix+i.inner.middleDegree
    (nativeKellerBarSideMergeFaces21 M i.inner.bSuffix (i.leftDegree+d)).map
        (nativeKellerMixedBarExteriorTotalBFacePhase21 F a b n i) =
      nativeKellerMixedBarExteriorTotalBMergeFaces21 F a b n i := by
  intro d
  rw [nativeKellerBarSideMergeFaces_addPhase21 M i.inner.bSuffix i.leftDegree d,List.map_map]
  exact congrArg (fun f => (nativeKellerBarSideMergeFaces21 M i.inner.bSuffix d).map f)
    (funext (nativeKellerMixedBarExteriorTotalBFacePhase_twist21 F a b n i))

#print axioms nativeKellerMixedBarExteriorCarryB_twist21
#print axioms nativeKellerMixedBarExteriorTotalBFacePhase_twist21
#print axioms nativeKellerMixedBarExteriorTotalBUnaryFaces_phase21
#print axioms nativeKellerMixedBarExteriorTotalBMergeFaces_phase21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
