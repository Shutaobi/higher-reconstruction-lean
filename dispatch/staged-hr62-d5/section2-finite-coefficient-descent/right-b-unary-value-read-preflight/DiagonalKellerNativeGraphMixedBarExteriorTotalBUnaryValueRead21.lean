import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalBPhase21
import HigherReconstruction.DiagonalKellerNativeHochBarSideUnaryAppendValues21

/-! Evaluate the literal B-unary face list on pure exterior tensors.
The left exterior phase is taken from TotalD's B-phase theorem.
The native read records supply the individual old/new B values
in the original order, with multiplicity. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped TensorProduct

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

abbrev nativeKellerMixedBarExteriorBValueIndex21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (W : NativeHochShape31 T b₁ I.cutB) :
    NativeGraphKellerIndex21 b₁ a₁ :=
  ⟨I.cutA,I.cutB,I.aPrefix,I.middleDegree,W⟩

abbrev nativeKellerMixedBarExteriorBValuePure21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ)
    (o : (L.hom a₁ a).X j) (x : nativeHochTensor31 L I.aPrefix)
    (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (v : nativeHochTuple31 M I.bSuffix) (e : (M.hom b b₁).X r) :
    NativeKellerMixedBarExteriorCell21 F a b I j r :=
  o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix v)) ⊗ₜ[k] e)

theorem nativeKellerMixedBarExteriorTotalBPhase_pure_read21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (o : (L.hom i.leftEnd a).X i.leftDegree) (x : nativeHochTensor31 L i.inner.aPrefix)
    (z : (M.hom i.inner.cutB (F.obj i.inner.cutA)).X i.inner.middleDegree)
    (v : nativeHochTuple31 M i.inner.bSuffix) (e : (M.hom b i.rightEnd).X i.rightDegree)
    (J : NativeKellerSideFaceRead21 M i.inner.bSuffix v) :
    let f := nativeKellerMixedBarExteriorTotalBFacePhase21 F a b n i J.face
    f.linear (nativeKellerMixedBarExteriorBValuePure21 F a b i.inner i.leftDegree i.rightDegree o x z v e) =
      nativeKellerMixedBarExteriorBValuePure21 F a b
        (nativeKellerMixedBarExteriorBValueIndex21 i.inner J.face.target)
        i.leftDegree i.rightDegree o x z J.values e := by
  dsimp only
  simp only [nativeKellerMixedBarExteriorTotalBFacePhase21,nativeKellerMixedBarExteriorCarryInside21,
    nativeKellerMixedInternalFaceFromB21,nativeKellerMixedBarExteriorBValuePure21,
    nativeKellerMixedBarExteriorBValueIndex21,TensorProduct.map_tmul,LinearMap.id_apply,J.read]

theorem nativeKellerMixedBarExteriorTotalBUnaryValues_eval21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (v : nativeHochTuple31 M i.inner.bSuffix)
    {V : Type h} (eval : NativeKellerMixedBarExteriorTotalFace21 F a b n i → V)
    (value : (Σ W : NativeHochShape31 T i.rightEnd i.inner.cutB, nativeHochTuple31 M W) → V)
    (heval : ∀ J : NativeKellerSideFaceRead21 M i.inner.bSuffix v,
      eval (nativeKellerMixedBarExteriorTotalBFacePhase21 F a b n i J.face) = value ⟨J.face.target,J.values⟩) :
    let d := i.leftDegree+(nativeHochDeg31 i.inner.aPrefix+i.inner.middleDegree)
    (nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b n i).map eval =
      (nativeKellerSideUnaryValues21 M i.inner.bSuffix v d).map value := by
  intro d
  let reads := nativeKellerSideUnaryReads21 M i.inner.bSuffix v d
  let lift := nativeKellerMixedBarExteriorTotalBFacePhase21 F a b n i
  have h₀ : (reads.map (fun J => J.face)).map lift =
      nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b n i :=
    (congrArg (fun fs => fs.map lift) (nativeKellerSideUnaryReads_faces21 M i.inner.bSuffix v d)).trans
      (nativeKellerMixedBarExteriorTotalBUnaryFaces_phase21 F a b n i)
  calc
    _ = (((reads.map (fun J => J.face)).map lift).map eval) := congrArg (fun fs => fs.map eval) h₀.symm
    _ = reads.map (fun J => eval (lift J.face)) := by simp only [List.map_map]
    _ = reads.map (fun J => value ⟨J.face.target,J.values⟩) :=
      congrArg (fun g => reads.map g) (funext heval)
    _ = _ := by simp only [nativeKellerSideUnaryValues21,List.map_map]

#print axioms nativeKellerMixedBarExteriorTotalBPhase_pure_read21
#print axioms nativeKellerMixedBarExteriorTotalBUnaryValues_eval21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
