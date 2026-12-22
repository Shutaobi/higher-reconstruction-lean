import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21

/-! Right exterior multiplication under the original left extra.
The actual appended last B letter is split off before multiplying
it by the old right exterior, in that order. Left insertion and
this raw product commute, and their original shorter-inside
Koszul phases differ by one. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalLeftRightOuter_tuple21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ)
    (o : (L.hom a₁ a).X j) (x : nativeHochTensor31 L I.aPrefix)
    (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (v : nativeHochTuple31 M I.bSuffix) (u : (M.hom b₀ b₁).X p) (y : (M.hom b b₀).X r) :
    let last := NativeHochShape31.cons (z:=b₁) p (.nil b₀)
    let full := nativeHochPureTensor31 (L:=M) (nativeHochShapeAppend31 I.bSuffix last)
      (nativeHochTupleAppend31 I.bSuffix last v (u,PUnit.unit))
    nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ j (rfl : p+r=p+r)
        (o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] full)) ⊗ₜ[k] y)) =
      o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix v)) ⊗ₜ[k]
        M.m (a:=b) (b:=b₀) (c:=b₁) (rfl : p+r=p+r) u y) := by
  intro last full
  let E := nativeKellerMixedLastBSplit21 F I b₀ p
  let c := x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix v)
  let Y := x ⊗ₜ[k] (z ⊗ₜ[k] full)
  let d := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ j (rfl : p+r=p+r)
  have hs : E Y=c ⊗ₜ[k] u := nativeKellerMixedLastBSplit_pure21 F I x z v u
  have hs' : E.symm (c ⊗ₜ[k] u)=Y := (congrArg E.symm hs).symm.trans (E.symm_apply_apply Y)
  exact (congrArg (fun v => d (o ⊗ₜ[k] (v ⊗ₜ[k] y))) hs').symm.trans
    (nativeKellerMixedBarExteriorRightRawOuter_split21 F a b I b₀ j (rfl : p+r=p+r) o c u y)

private theorem totalLeftRightOuter_raw21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ) :
    let J := nativeKellerMixedAppendLastB21 I b₀ p
    let I' := nativeGraphKellerIndexPrepend21 a j I
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b J j r
    let s' := nativeKellerMixedBarExteriorLeftExtra21 F a b I j (p+r)
    let d₀ := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ j (rfl : p+r=p+r)
    let d₁ := nativeKellerMixedBarExteriorRightRawOuter21 F a b I' b₀ 0 (rfl : p+r=p+r)
    d₁.comp s=s'.comp d₀ := by
  intro J I' s s' d₀ d₁
  let n := nativeKellerMixedBarExteriorDegree21 J j r
  let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,J,j,r,rfl⟩
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o x z v₀ y q
  let last := NativeHochShape31.cons (z:=b₁) p (.nil b₀)
  obtain ⟨v,w,hw⟩ := nativeKellerOriginalTupleAppend_exists21 M I.bSuffix last v₀
  rcases w with ⟨u,unit⟩
  cases unit
  subst v₀
  let A := nativeHochPureTensor31 (L:=L) I.aPrefix x
  let B := nativeHochPureTensor31 (L:=M) I.bSuffix v
  let B' := nativeHochPureTensor31 (L:=M) (nativeHochShapeAppend31 I.bSuffix last)
    (nativeHochTupleAppend31 I.bSuffix last v (u,PUnit.unit))
  let v' := M.m (a:=b) (b:=b₀) (c:=b₁) (rfl : p+r=p+r) u y
  let out : NativeKellerMixedBarExteriorCell21 F a b I' 0 (p+r) :=
    L.id a ⊗ₜ[k] (((o ⊗ₜ[k] A) ⊗ₜ[k] (z ⊗ₜ[k] B)) ⊗ₜ[k] v')
  have h₁ : d₁ (s q)=out :=
    (congrArg d₁ (nativeKellerMixedBarExteriorLeftExtra_pure21 F a b J j r o A (z ⊗ₜ[k] B') y)).trans
      (totalLeftRightOuter_tuple21 F a b I' b₀ 0 p r (L.id a) (o ⊗ₜ[k] A) z v u y)
  have h₀ : s' (d₀ q)=out :=
    (congrArg s' (totalLeftRightOuter_tuple21 F a b I b₀ j p r o A z v u y)).trans
      (nativeKellerMixedBarExteriorLeftExtra_pure21 F a b I j (p+r) o A (z ⊗ₜ[k] B) v')
  exact h₁.trans h₀.symm

private theorem totalLeftRightOuter_twist_apply21 {X : Type*} {Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (j : ℤ) (f : X →ₗ[k] Y) (x : X) : (twist j f) x=twist j (f x) := by
  by_cases h : j%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply]

private theorem totalLeftRightOuter_signed21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ)
    (x : NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b₀ p) j r) :
    let J := nativeKellerMixedAppendLastB21 I b₀ p
    let I' := nativeGraphKellerIndexPrepend21 a j I
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b J j r
    let s' := nativeKellerMixedBarExteriorLeftExtra21 F a b I j (p+r)
    let d₀ := nativeKellerMixedBarExteriorRightSignedOuter21 F a b I b₀ j (rfl : p+r=p+r)
    let d₁ := nativeKellerMixedBarExteriorRightSignedOuter21 F a b I' b₀ 0 (rfl : p+r=p+r)
    d₁ (s x)= -(s' (d₀ x)) := by
  intro J I' s s' d₀ d₁
  let g₀ := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ j (rfl : p+r=p+r)
  let g₁ := nativeKellerMixedBarExteriorRightRawOuter21 F a b I' b₀ 0 (rfl : p+r=p+r)
  let d := j+nativeGraphKellerCellOutDegree21 I 0
  let d' := 0+nativeGraphKellerCellOutDegree21 I' 0
  let z := s' (g₀ x)
  have hRaw : g₁ (s x)=z :=
    LinearMap.congr_fun (totalLeftRightOuter_raw21 F a b I b₀ j p r) x
  have hDegree : d'=d-1 := by
    change 0+(((j-1+nativeHochDeg31 I.aPrefix)+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0) =
      (j+((nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0))-1
    omega
  have h₁ : d₁ (s x)=twist d z := by
    change -((twist d' g₁) (s x))=_
    calc
      _ = -twist d' (g₁ (s x)) := congrArg Neg.neg (totalLeftRightOuter_twist_apply21 d' g₁ (s x))
      _ = -twist d' z := congrArg (fun y => -twist d' y) hRaw
      _ = -twist (d-1) z := congrArg (fun e : ℤ => -twist e z) hDegree
      _ = -(-twist d z) := congrArg Neg.neg (nativeKellerBarSideFace_twistPred21 d z)
      _ = _ := neg_neg _
  have h₀ : -(s' (d₀ x))=twist d z := by
    change -(s' (-((twist d g₀) x)))=_
    calc
      _ = -(s' (-(twist d (g₀ x)))) :=
        congrArg (fun y => -(s' (-y))) (totalLeftRightOuter_twist_apply21 d g₀ x)
      _ = -(-(s' (twist d (g₀ x)))) := congrArg Neg.neg (map_neg s' _)
      _ = s' (twist d (g₀ x)) := neg_neg _
      _ = _ := twist_map s' d (g₀ x)
  exact h₁.trans h₀.symm

theorem nativeKellerMixedBarExteriorTotalLeftInheritedRightOuter_append_extra21 {n : ℤ}
    {b₁ : T} {a₁ : S} (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (nativeKellerMixedAppendLastB21 I b₀ p) j r=n)
    (x : NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b₀ p) j r) :
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,nativeKellerMixedAppendLastB21 I b₀ p,j,r,e⟩
    let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner j r
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorLeftExtraIndex21 a K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorLeftExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    ((nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b (n-1) iH).map evalAfter).sum+
      ((nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i).map evalBefore).sum=0 := by
  intro i iH s evalAfter evalBefore
  let I' := nativeGraphKellerIndexPrepend21 a j I
  let f₀ := nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I b₀ j p r e
  let f₁ := nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I' b₀ 0 p r iH.total
  have hOld : nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i=[f₀] :=
    nativeKellerMixedBarExteriorTotalRightOuterFaces_append21 F a b I b₀ j p r e
  have hNew : nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b (n-1) iH=[f₁] :=
    nativeKellerMixedBarExteriorTotalRightOuterFaces_append21 F a b I' b₀ 0 p r iH.total
  have hPair : evalAfter f₁+evalBefore f₀=0 := by
    let read := nativeKellerMixedBarExteriorTotalRead21 F a b n I' 0 (p+r)
    let y := nativeKellerMixedBarExteriorLeftExtra21 F a b I j (p+r) (f₀.linear x)
    have he : f₁.linear (s x)= -y := totalLeftRightOuter_signed21 F a b I b₀ j p r x
    change read (f₁.linear (s x))+read y=0
    calc
      _ = read (-y)+read y := congrArg (fun z => read z+read y) he
      _ = -(read y)+read y := congrArg (fun z => z+read y) (map_neg read y)
      _ = _ := neg_add_cancel _
  rw [hNew,hOld]
  change (evalAfter f₁+0)+(evalBefore f₀+0)=0
  simpa only [add_zero] using hPair

#print axioms nativeKellerMixedBarExteriorTotalLeftInheritedRightOuter_append_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
