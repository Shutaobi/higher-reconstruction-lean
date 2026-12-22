import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalBPhase21

/-! Both original B subrosters in the left-extra homotopy.
The old B letters, their targets, order and repetitions are
preserved. The total B seed phase drops by one after the left
insertion, so every inherited B unary and merge cancels. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalLeftB_inherited21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j r : ℤ) (B : NativeKellerBarSideFace21 M I.bSuffix) :
    let I' := nativeGraphKellerIndexPrepend21 a j I
    let f := nativeKellerMixedInternalFaceFromB21 F I B
    let J := f.target
    let f' := nativeKellerMixedInternalFaceFromB21 F I' (nativeKellerBarSideFaceTwist21 M (-1) B)
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b I j r
    let s' := nativeKellerMixedBarExteriorLeftExtra21 F a b J j r
    let d₀ := nativeKellerMixedBarExteriorCarryInside21 F a b I f j r
    let d₁ := nativeKellerMixedBarExteriorCarryInside21 F a b I' f' 0 r
    d₁.comp s= -(s'.comp d₀) := by
  intro I' f J f' s s' d₀ d₁
  let J' := nativeGraphKellerIndexPrepend21 a j J
  let eO : (L.hom a₁ a).X j →ₗ[k] (L.hom a₁ a).X j := LinearMap.id
  let eA : nativeHochTensor31 L I.aPrefix →ₗ[k] nativeHochTensor31 L I.aPrefix := LinearMap.id
  let eA' : nativeHochTensor31 L I'.aPrefix →ₗ[k] nativeHochTensor31 L J'.aPrefix := LinearMap.id
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let eP : P →ₗ[k] P := LinearMap.id
  let eR : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r := LinearMap.id
  let g := TensorProduct.map eP B.linear
  let d' := nativeKellerMixedBarExteriorCarryInside21 F a b I'
    (nativeKellerMixedInternalFaceFromB21 F I' B) 0 r
  have hId : TensorProduct.map eO eA=eA' := by
    apply TensorProduct.ext'
    intro o z
    exact TensorProduct.map_tmul eO eA o z
  have hTail : d'.comp s=s'.comp d₀ := by
    change (nativeKellerMixedBarExteriorTailMap21 F a b I' J' 0 eA' g eR).comp s = _
    calc
      _ = (nativeKellerMixedBarExteriorTailMap21 F a b I' J' 0 (TensorProduct.map eO eA) g eR).comp s :=
        congrArg (fun f => (nativeKellerMixedBarExteriorTailMap21 F a b I' J' 0 f g eR).comp s) hId.symm
      _ = _ := nativeKellerMixedBarExteriorTailMap_extra21 F a b I J j eA g eR
  have hp : d₁=twist (-1) d' := nativeKellerMixedBarExteriorCarryB_twist21 F a b I' 0 r (-1) B
  have hn : twist (-1) d'= -d' := by
    simp only [twist,if_neg (show (-1 : ℤ)%2≠0 by decide)]
  calc
    _ = (-d').comp s := congrArg (fun f => f.comp s) (hp.trans hn)
    _ = -(d'.comp s) := by
      apply LinearMap.ext
      intro x
      rfl
    _ = _ := congrArg Neg.neg hTail

theorem nativeKellerMixedBarExteriorTotalLeftInheritedBSector_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner i.leftDegree i.rightDegree
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorLeftExtraIndex21 a K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorLeftExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    (((nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b (n-1) iH).map evalAfter).sum+
      ((nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b n i).map evalBefore).sum=0) ∧
    (((nativeKellerMixedBarExteriorTotalBMergeFaces21 F a b (n-1) iH).map evalAfter).sum+
      ((nativeKellerMixedBarExteriorTotalBMergeFaces21 F a b n i).map evalBefore).sum=0) := by
  intro iH s evalAfter evalBefore
  let I := i.inner
  let j := i.leftDegree
  let r := i.rightDegree
  let d := j+(nativeHochDeg31 I.aPrefix+I.middleDegree)
  let d' := iH.leftDegree+(nativeHochDeg31 iH.inner.aPrefix+iH.inner.middleDegree)
  let step := nativeKellerBarSideFaceTwist21 M (-1) (s:=I.bSuffix)
  let old := nativeKellerMixedBarExteriorTotalBFacePhase21 F a b n i
  let new := nativeKellerMixedBarExteriorTotalBFacePhase21 F a b (n-1) iH
  let g₀ := fun B : NativeKellerBarSideFace21 M I.bSuffix => evalBefore (old B)
  let g₁ := fun B : NativeKellerBarSideFace21 M I.bSuffix => evalAfter (new (step B))
  have hTerm (B : NativeKellerBarSideFace21 M I.bSuffix) : g₁ B= -(g₀ B) := by
    let J := (nativeKellerMixedInternalFaceFromB21 F I B).target
    let J' := nativeGraphKellerIndexPrepend21 a j J
    let read := nativeKellerMixedBarExteriorTotalRead21 F a b n J' 0 r
    have e : (new (step B)).linear (s x)=
        -(nativeKellerMixedBarExteriorLeftExtra21 F a b J j r ((old B).linear x)) :=
      LinearMap.congr_fun (totalLeftB_inherited21 F a b I j r B) x
    exact (congrArg read e).trans (map_neg read _)
  have hSum (ls : List (NativeKellerBarSideFace21 M I.bSuffix)) :
      (ls.map g₁).sum= -((ls.map g₀).sum) := by
    induction ls with
    | nil => simp only [List.map_nil,List.sum_nil,neg_zero]
    | cons B ls ih =>
      change g₁ B+(ls.map g₁).sum= -(g₀ B+(ls.map g₀).sum)
      calc
        _ = -g₀ B + -(ls.map g₀).sum := congrArg₂ (fun x y => x+y) (hTerm B) ih
        _ = -(ls.map g₀).sum + -g₀ B := add_comm _ _
        _ = _ := (neg_add_rev _ _).symm
  have hCancel (ls : List (NativeKellerBarSideFace21 M I.bSuffix)) :
      (ls.map g₁).sum+(ls.map g₀).sum=0 :=
    (congrArg (fun z => z+(ls.map g₀).sum) (hSum ls)).trans (neg_add_cancel _)
  have hShift : d'=(-1)+d := by
    change 0+((j-1+nativeHochDeg31 I.aPrefix)+I.middleDegree) =
      (-1)+(j+(nativeHochDeg31 I.aPrefix+I.middleDegree))
    omega
  constructor
  · rw [← nativeKellerMixedBarExteriorTotalBUnaryFaces_phase21 F a b (n-1) iH,
        ← nativeKellerMixedBarExteriorTotalBUnaryFaces_phase21 F a b n i]
    change (((nativeKellerBarSideUnaryFaces21 M I.bSuffix d').map new).map evalAfter).sum+
      (((nativeKellerBarSideUnaryFaces21 M I.bSuffix d).map old).map evalBefore).sum=0
    rw [hShift,nativeKellerBarSideUnaryFaces_addPhase21 M I.bSuffix (-1) d]
    simpa only [List.map_map] using hCancel (nativeKellerBarSideUnaryFaces21 M I.bSuffix d)
  · rw [← nativeKellerMixedBarExteriorTotalBMergeFaces_phase21 F a b (n-1) iH,
        ← nativeKellerMixedBarExteriorTotalBMergeFaces_phase21 F a b n i]
    change (((nativeKellerBarSideMergeFaces21 M I.bSuffix d').map new).map evalAfter).sum+
      (((nativeKellerBarSideMergeFaces21 M I.bSuffix d).map old).map evalBefore).sum=0
    rw [hShift,nativeKellerBarSideMergeFaces_addPhase21 M I.bSuffix (-1) d]
    simpa only [List.map_map] using hCancel (nativeKellerBarSideMergeFaces21 M I.bSuffix d)

#print axioms nativeKellerMixedBarExteriorTotalLeftInheritedBSector_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
