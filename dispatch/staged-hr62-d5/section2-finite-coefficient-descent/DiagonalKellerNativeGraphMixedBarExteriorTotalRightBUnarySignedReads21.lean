import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalBUnaryValueRead21

/-! Actual ordered B-unary sector before and after the original H_R.
The old B face raises the inside degree, which flips the H_R sign.
Both lists are read on the same graded total via the literal same
LastBSplit pure read and the closed exterior-right identity. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem rightBUnary_negTwist_apply21 {X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (d : ℤ) (f : X →ₗ[k] Y) (x : X) : (-(twist d f)) x = -(twist d (f x)) := by
  by_cases h : d%2=0
  · simp only [twist,if_pos h,LinearMap.neg_apply]
  · simp only [twist,if_neg h,LinearMap.neg_apply]

private theorem rightBUnary_mapTwist21 {X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (d : ℤ) (f : X →ₗ[k] Y) (x : X) : f (twist d x)=twist d (f x) := by
  by_cases h : d%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,map_neg]

abbrev nativeKellerMixedBarExteriorTotalRightBUnaryTag21 (n : ℤ) {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j : ℤ)
    (o : (L.hom a₁ a).X j) (x : nativeHochTensor31 L I.aPrefix)
    (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (Q : Σ W : NativeHochShape31 T b I.cutB, nativeHochTuple31 M W) :
    NativeKellerMixedBarExteriorTotal21 F a b n :=
  let K : NativeGraphKellerIndex21 b a₁ := ⟨I.cutA,I.cutB,I.aPrefix,I.middleDegree,Q.1⟩
  nativeKellerMixedBarExteriorTotalRead21 F a b n K j 0
    (nativeKellerMixedBarExteriorBValuePure21 F a b K j 0 o x z Q.2 (M.id b))

theorem nativeKellerMixedBarExteriorTotalRightBUnaryBefore_pure21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (o : (L.hom i.leftEnd a).X i.leftDegree) (x : nativeHochTensor31 L i.inner.aPrefix)
    (z : (M.hom i.inner.cutB (F.obj i.inner.cutA)).X i.inner.middleDegree)
    (v : nativeHochTuple31 M i.inner.bSuffix) (e : (M.hom b i.rightEnd).X i.rightDegree) :
    let I := i.inner
    let j := i.leftDegree
    let r := i.rightDegree
    let u := nativeKellerMixedBarExteriorBValuePure21 F a b I j r o x z v e
    let d := j+(nativeHochDeg31 I.aPrefix+I.middleDegree)
    let σ := j+nativeGraphKellerCellOutDegree21 I 0
    let put := nativeKellerMixedBarExteriorTotalRightBUnaryTag21 F a b n I j o x z
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorRightExtraIndex21 b K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorRightExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear u))
    (nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b n i).map evalBefore =
      (nativeKellerSideUnaryValues21 M I.bSuffix v d).map (fun Q =>
        twist σ (put (nativeKellerSideUnaryValueAppendLast21 M e Q))) := by
  intro I j r u d σ put evalBefore
  refine nativeKellerMixedBarExteriorTotalBUnaryValues_eval21 F a b n i v evalBefore _ ?_
  intro J
  let f := nativeKellerMixedBarExteriorTotalBFacePhase21 F a b n i J.face
  let K := nativeKellerMixedBarExteriorBValueIndex21 I J.face.target
  let K' := nativeKellerMixedAppendLastB21 K b r
  let read := nativeKellerMixedBarExteriorTotalRead21 F a b n K' j 0
  let y := nativeKellerMixedBarExteriorBValuePure21 F a b K j r o x z J.values e
  let s := nativeKellerMixedBarExteriorRightExtra21 F a b K j r
  let raw := nativeKellerMixedBarExteriorRightRawExtra21 F a b K j r
  let τ := j+nativeGraphKellerCellOutDegree21 K 0
  let q := nativeKellerSideUnaryValueAppendLast21 M e ⟨J.face.target,J.values⟩
  have hy : f.linear u=y := nativeKellerMixedBarExteriorTotalBPhase_pure_read21 F a b n i o x z v e J
  have hτ : τ=σ+1 := by
    have hJ := (nativeKellerMixedInternalFaceFromB21 F I J.face).degree_match 0
    change j+nativeGraphKellerCellOutDegree21 K 0=j+nativeGraphKellerCellOutDegree21 I 0+1
    change nativeGraphKellerCellOutDegree21 K 0 = nativeGraphKellerCellOutDegree21 I (0+1) at hJ
    unfold nativeGraphKellerCellOutDegree21 at hJ ⊢
    omega
  have hp : read (raw y)=put q :=
    congrArg read (nativeKellerMixedBarExteriorRightRawExtra_pure21 F a b K j r o x z J.values e)
  calc
    _ = read (s y) := congrArg (fun y => read (s y)) hy
    _ = read (-(twist τ (raw y))) := congrArg read (rightBUnary_negTwist_apply21 τ raw y)
    _ = read (twist σ (raw y)) := by rw [hτ,twist_succ,neg_neg]
    _ = twist σ (read (raw y)) := rightBUnary_mapTwist21 σ read (raw y)
    _ = _ := congrArg (twist σ) hp

theorem nativeKellerMixedBarExteriorTotalRightBUnaryAfter_pure21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (o : (L.hom i.leftEnd a).X i.leftDegree) (x : nativeHochTensor31 L i.inner.aPrefix)
    (z : (M.hom i.inner.cutB (F.obj i.inner.cutA)).X i.inner.middleDegree)
    (v : nativeHochTuple31 M i.inner.bSuffix) (e : (M.hom b i.rightEnd).X i.rightDegree) :
    let I := i.inner
    let j := i.leftDegree
    let r := i.rightDegree
    let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
    let V := NativeHochShape31.cons (z:=i.rightEnd) r (.nil b)
    let v' := nativeHochTupleAppend31 I.bSuffix V v (e,PUnit.unit)
    let u := nativeKellerMixedBarExteriorBValuePure21 F a b I j r o x z v e
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b I j r
    let d := j+(nativeHochDeg31 I.aPrefix+I.middleDegree)
    let σ := j+nativeGraphKellerCellOutDegree21 I 0
    let put := nativeKellerMixedBarExteriorTotalRightBUnaryTag21 F a b n I j o x z
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s u))
    (nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b (n-1) iH).map evalAfter =
      (nativeKellerSideUnaryValues21 M iH.inner.bSuffix v' d).map (fun Q => -(twist σ (put Q))) := by
  intro I j r iH V v' u s d σ put evalAfter
  let y := nativeKellerMixedBarExteriorBValuePure21 F a b iH.inner j 0 o x z v' (M.id b)
  let raw := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r
  have hs : s u= -(twist σ y) :=
    (rightBUnary_negTwist_apply21 σ raw u).trans
      (congrArg (fun y => -(twist σ y)) (nativeKellerMixedBarExteriorRightRawExtra_pure21 F a b I j r o x z v e))
  refine nativeKellerMixedBarExteriorTotalBUnaryValues_eval21 F a b (n-1) iH v' evalAfter _ ?_
  intro J
  let f := nativeKellerMixedBarExteriorTotalBFacePhase21 F a b (n-1) iH J.face
  let read := nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
  let g := read.comp f.linear
  have hg : g y=put ⟨J.face.target,J.values⟩ :=
    congrArg read (nativeKellerMixedBarExteriorTotalBPhase_pure_read21 F a b (n-1) iH o x z v' (M.id b) J)
  calc
    _ = g (s u) := rfl
    _ = g (-(twist σ y)) := congrArg g hs
    _ = -(g (twist σ y)) := map_neg g _
    _ = -(twist σ (g y)) := congrArg Neg.neg (rightBUnary_mapTwist21 σ g y)
    _ = _ := congrArg (fun y => -(twist σ y)) hg

#print axioms nativeKellerMixedBarExteriorTotalRightBUnaryBefore_pure21
#print axioms nativeKellerMixedBarExteriorTotalRightBUnaryAfter_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
