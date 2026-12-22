import HigherReconstruction.DiagonalKellerNativeHochBarSidePairUnderPrefixLookup21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalPureAAHeadRead21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalPureAPairRank21

/-! Match a numbered pair path on the actual A shape with its two
entries of the original nested Total roster and their literal read.
No prefix placement or vanishing statement is assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalD2_pureAAPairLookup_read21
    (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (j₀ j₁ : ℕ) (A : NativeKellerSidePairSite21 i.inner.aPrefix)
    (B : NativeKellerSidePairSite21 (nativeKellerSidePairFace21 L A 0).target)
    (h₀ : (nativeKellerSidePairSites21 i.inner.aPrefix)[j₀]?=some A)
    (h₁ : (nativeKellerSidePairSites21 (nativeKellerSidePairFace21 L A 0).target)[j₁]?=some B)
    (o : (L.hom i.leftEnd a).X i.leftDegree) (v : nativeHochTuple31 L i.inner.aPrefix)
    (Y : (M.hom i.inner.cutB (F.obj i.inner.cutA)).X i.inner.middleDegree ⊗[k]
      nativeHochTensor31 M i.inner.bSuffix)
    (y : (M.hom b i.rightEnd).X i.rightDegree) :
    let I := i.inner
    let A₀ := nativeKellerSidePairFace21 L A 0
    let A₁ := nativeKellerSidePairFace21 L B 0
    let U := nativeKellerMixedInternalFaceFromA21 F I A₀
    let V := nativeKellerMixedInternalFaceFromA21 F U.target A₁
    let f := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let g := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f.target V
    let lo {N : ℤ} (z : NativeKellerMixedBarExteriorIndex21 S T N) :=
      nativeKellerMixedBarExteriorTotalLeftD21 F a b N z ::
        nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b N z
    let read (Q : Σ W : NativeHochShape31 S I.cutA i.leftEnd, nativeHochTuple31 L W) :=
      let J : NativeGraphKellerIndex21 i.rightEnd i.leftEnd := ⟨I.cutA,I.cutB,Q.1,I.middleDegree,I.bSuffix⟩
      nativeKellerMixedBarExteriorTotalRead21 F a b ((n+1)+1) J i.leftDegree i.rightDegree
        (o ⊗ₜ[k] ((nativeHochPureTensor31 (L:=L) Q.1 Q.2 ⊗ₜ[k] Y) ⊗ₜ[k] y))
    (nativeKellerMixedBarExteriorTotalFaces21 F a b n i)[(lo i).length+(2*j₀+1)]?=some f ∧
    (nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f.target)[(lo f.target).length+(2*j₁+1)]?=some g ∧
    (((nativeKellerSidePairTupleReadAt21 L 0 j₀ ⟨I.aPrefix,v⟩).bind
      (nativeKellerSidePairTupleReadAt21 L 0 j₁)).map read)=
      some (nativeKellerMixedBarExteriorTotalFaceRead21 F a b g
        (f.linear (o ⊗ₜ[k] ((nativeHochPureTensor31 (L:=L) I.aPrefix v ⊗ₜ[k] Y) ⊗ₜ[k] y)))) := by
  intro I A₀ A₁ U V f g lo read
  have hFirst : (nativeKellerMixedBarExteriorTotalFaces21 F a b n i)[(lo i).length+(2*j₀+1)]?=some f :=
    nativeKellerMixedBarExteriorTotalFaces_ApairAt21 F a b n i j₀ A h₀
  have hSecond : (nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f.target)[(lo f.target).length+(2*j₁+1)]?=some g :=
    nativeKellerMixedBarExteriorTotalFaces_ApairAt21 F a b (n+1) f.target j₁ B h₁
  let t₀ := nativeKellerSidePairTuples21 L A 0 v
  let t₁ := nativeKellerSidePairTuples21 L B 0 t₀
  let Q₀ : Σ W : NativeHochShape31 S I.cutA i.leftEnd, nativeHochTuple31 L W := ⟨A₀.target,t₀⟩
  let Q₁ : Σ W : NativeHochShape31 S I.cutA i.leftEnd, nativeHochTuple31 L W := ⟨A₁.target,t₁⟩
  have hLoc₀ : nativeKellerSidePairTupleReadAt21 L 0 j₀ ⟨I.aPrefix,v⟩=some Q₀ := by
    change ((nativeKellerSidePairSites21 I.aPrefix)[j₀]?).map (fun J =>
      ⟨(nativeKellerSidePairFace21 L J 0).target,nativeKellerSidePairTuples21 L J 0 v⟩)=_
    rw [h₀,Option.map_some]
  have hLoc₁ : nativeKellerSidePairTupleReadAt21 L 0 j₁ Q₀=some Q₁ := by
    change ((nativeKellerSidePairSites21 A₀.target)[j₁]?).map (fun J =>
      ⟨(nativeKellerSidePairFace21 L J 0).target,nativeKellerSidePairTuples21 L J 0 t₀⟩)=_
    rw [h₁,Option.map_some]
  let x := nativeHochPureTensor31 (L:=L) I.aPrefix v
  have ht : A₁.linear (A₀.linear x)=nativeHochPureTensor31 (L:=L) A₁.target t₁ :=
    (congrArg A₁.linear (nativeKellerSidePairFace_pure21 L A 0 v)).trans
      (nativeKellerSidePairFace_pure21 L B 0 t₀)
  have hRead : nativeKellerMixedBarExteriorTotalFaceRead21 F a b g
      (f.linear (o ⊗ₜ[k] ((x ⊗ₜ[k] Y) ⊗ₜ[k] y)))=read Q₁ :=
    (nativeKellerMixedBarExteriorTotalInsideAA_pair_read21 F a b n i A₀ A₁ o x Y y).trans
      (congrArg (fun u : nativeHochTensor31 L A₁.target =>
        nativeKellerMixedBarExteriorTotalRead21 F a b ((n+1)+1) V.target i.leftDegree i.rightDegree
          (o ⊗ₜ[k] ((u ⊗ₜ[k] Y) ⊗ₜ[k] y))) ht)
  have hPath : (nativeKellerSidePairTupleReadAt21 L 0 j₀ ⟨I.aPrefix,v⟩).bind
      (nativeKellerSidePairTupleReadAt21 L 0 j₁)=some Q₁ :=
    (congrArg (fun t => t.bind (nativeKellerSidePairTupleReadAt21 L 0 j₁)) hLoc₀).trans hLoc₁
  exact ⟨hFirst,hSecond,(congrArg (Option.map read) hPath).trans (congrArg Option.some hRead.symm)⟩

#print axioms nativeKellerMixedBarExteriorTotalD2_pureAAPairLookup_read21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
