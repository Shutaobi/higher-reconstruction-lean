import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightBUnarySignedReads21

/-! The unique new signed B-unary value after H_R cancels the
original exterior-right unary. The same LastBSplit and same
exterior identity are used for both reads, with r raised to r+1. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem rightBUnaryLast_twist_apply21 {X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (d : ℤ) (f : X →ₗ[k] Y) (x : X) : (twist d f) x=twist d (f x) := by
  by_cases h : d%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply]

theorem nativeKellerMixedBarExteriorTotalRightBUnaryLastExterior_pure21 (n : ℤ)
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
    let f := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
    let K := f.target
    let K' := nativeKellerMixedBarExteriorRightExtraIndex21 b K
    let out := nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
      (nativeKellerMixedBarExteriorRightExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear u))
    -(twist σ (put (nativeKellerSideUnaryLastValue21 M I.bSuffix e v d))) + out=0 := by
  intro I j r u d σ put f K K' out
  let de := (M.hom b i.rightEnd).d r e
  let letter := fun y : (M.hom b i.rightEnd).X (r+1) =>
    nativeKellerMixedBarExteriorBValuePure21 F a b I j (r+1) o x z v y
  let outside := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b I j r
  let raw := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j (r+1)
  let read := nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner j 0
  let s := nativeKellerMixedBarExteriorRightExtra21 F a b I j (r+1)
  let Y := x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix v)
  have hu : f.linear u=twist σ (letter de) :=
    (rightBUnaryLast_twist_apply21 σ outside u).trans
      (congrArg (twist σ) (nativeKellerMixedBarExteriorRightRawOutsideD_pure21 F a b I j r o Y e))
  have hs : s (twist σ (letter de))= -(raw (letter de)) := by
    change (-(twist σ raw)) (twist σ (letter de))= -(raw (letter de))
    by_cases h : σ%2=0
    · simp only [twist,if_pos h,LinearMap.neg_apply]
    · simp only [twist,if_neg h,LinearMap.neg_apply,map_neg,neg_neg]
  have hOut : out= -(read (raw (letter de))) :=
    (congrArg (fun y => read (s y)) hu).trans
      ((congrArg read hs).trans (map_neg read _))
  have hTag (y : (M.hom b i.rightEnd).X (r+1)) :
      put (nativeKellerSideUnaryValueAppendLast21 M y ⟨I.bSuffix,v⟩) = read (raw (letter y)) :=
    (congrArg read (nativeKellerMixedBarExteriorRightRawExtra_pure21 F a b I j (r+1) o x z v y)).symm
  have hPhase : d+nativeHochDeg31 I.bSuffix=σ := by
    change (j+(nativeHochDeg31 I.aPrefix+I.middleDegree))+nativeHochDeg31 I.bSuffix =
      j+((nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0)
    omega
  have hLast : -(twist σ (put (nativeKellerSideUnaryLastValue21 M I.bSuffix e v d))) =
      read (raw (letter de)) := by
    change -(twist σ (put (nativeKellerSideUnaryValueAppendLast21 M
      (-twist (d+nativeHochDeg31 I.bSuffix) de) ⟨I.bSuffix,v⟩))) = read (raw (letter de))
    rw [hPhase,hTag]
    by_cases h : σ%2=0
    · simp only [twist,if_pos h]
      have hLetter : letter (-de)= -(letter de) := by
        change o ⊗ₜ[k] (Y ⊗ₜ[k] (-de))= -(o ⊗ₜ[k] (Y ⊗ₜ[k] de))
        rw [TensorProduct.tmul_neg,TensorProduct.tmul_neg]
      rw [hLetter,map_neg,map_neg,neg_neg]
    · simp only [twist,if_neg h,neg_neg]
  exact (congrArg₂ (fun x y => x+y) hLast hOut).trans (add_neg_cancel _)

#print axioms nativeKellerMixedBarExteriorTotalRightBUnaryLastExterior_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
