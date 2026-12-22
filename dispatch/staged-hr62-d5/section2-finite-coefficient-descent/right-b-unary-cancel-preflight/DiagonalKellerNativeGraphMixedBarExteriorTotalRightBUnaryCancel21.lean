import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightBUnaryLastExterior21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! The entire actual B unary sector in D H_R + H_R D.
Its original ordered list is partitioned into inherited reads
and its unique new last letter. The inherited lists cancel
with multiplicity; the new last term cancels old exterior d. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalRightBUnary_negSum21 {A V : Type*} [AddCommGroup V]
    (l : List A) (c : A → V) : (l.map (fun x => -(c x))).sum= -((l.map c).sum) := by
  induction l with
  | nil => exact neg_zero.symm
  | cons x l ih =>
    change -(c x)+(l.map (fun x => -(c x))).sum= -(c x+(l.map c).sum)
    rw [ih]
    exact (add_comm _ _).trans (neg_add_rev _ _).symm

private theorem totalRightBUnary_sumApply21 {A X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (l : List A) (m : A → X →ₗ[k] Y) (x : X) : ((l.map m).sum) x=(l.map (fun q => m q x)).sum := by
  induction l with
  | nil => exact LinearMap.zero_apply x
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,ih]

private def totalRightBUnaryAfter21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) (nativeKellerMixedBarExteriorRightExtraIndex21 b i)) :
    NativeKellerMixedBarGradedExteriorCell21 F a b n i →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b n :=
  (nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree).comp
    (f.linear.comp (nativeKellerMixedBarExteriorRightExtra21 F a b i.inner i.leftDegree i.rightDegree))

private def totalRightBUnaryBefore21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i) :
    NativeKellerMixedBarGradedExteriorCell21 F a b n i →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b n :=
  let K := f.target
  let K' := nativeKellerMixedBarExteriorRightExtraIndex21 b K
  let H := nativeKellerMixedBarExteriorRightExtra21 F a b K.inner K.leftDegree K.rightDegree
  (nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree).comp (H.comp f.linear)

private theorem totalRightBUnary_pureCancel21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (o : (L.hom i.leftEnd a).X i.leftDegree) (x : nativeHochTensor31 L i.inner.aPrefix)
    (z : (M.hom i.inner.cutB (F.obj i.inner.cutA)).X i.inner.middleDegree)
    (v : nativeHochTuple31 M i.inner.bSuffix) (e : (M.hom b i.rightEnd).X i.rightDegree) :
    let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
    let w := nativeKellerMixedBarExteriorBValuePure21 F a b i.inner i.leftDegree i.rightDegree o x z v e
    let fR := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
    let after := totalRightBUnaryAfter21 F a b n i
    let before := totalRightBUnaryBefore21 F a b n i
    ((nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b (n-1) iH).map (fun f => after f w)).sum+
    ((nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b n i).map (fun f => before f w)).sum+
      before fR w = 0 := by
  intro iH w fR after before
  let I := i.inner
  let j := i.leftDegree
  let r := i.rightDegree
  let d := j+(nativeHochDeg31 I.aPrefix+I.middleDegree)
  let σ := j+nativeGraphKellerCellOutDegree21 I 0
  let H := NativeHochShape31.cons (z:=i.rightEnd) r (.nil b)
  let v' := nativeHochTupleAppend31 I.bSuffix H v (e,PUnit.unit)
  let put := nativeKellerMixedBarExteriorTotalRightBUnaryTag21 F a b n I j o x z
  let old := nativeKellerSideUnaryValues21 M I.bSuffix v d
  let newValues := nativeKellerSideUnaryValues21 M iH.inner.bSuffix v' d
  let append := nativeKellerSideUnaryValueAppendLast21 M (y:=I.cutB) e
  let fresh := nativeKellerSideUnaryLastValue21 M I.bSuffix e v d
  let aVal := fun q => -(twist σ (put q))
  let bVal := fun q => twist σ (put (append q))
  have hAfter : ((nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b (n-1) iH).map
      (fun f => after f w)) = newValues.map aVal :=
    nativeKellerMixedBarExteriorTotalRightBUnaryAfter_pure21 F a b n i o x z v e
  have hBefore : ((nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b n i).map
      (fun f => before f w)) = old.map bVal :=
    nativeKellerMixedBarExteriorTotalRightBUnaryBefore_pure21 F a b n i o x z v e
  have ha : newValues=old.map append ++ [fresh] :=
    nativeKellerSideUnaryValues_appendLast21 M I.bSuffix e v d
  have hs : (newValues.map aVal).sum = -((old.map bVal).sum)+aVal fresh := by
    calc
      _ = (((old.map append ++ [fresh]).map aVal).sum) := congrArg (fun l => (l.map aVal).sum) ha
      _ = (old.map (fun q => -(bVal q))).sum+aVal fresh := by
        simp only [List.map_append,List.sum_append,List.map_map,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,add_zero]
      _ = _ := congrArg (fun c => c+aVal fresh) (totalRightBUnary_negSum21 old bVal)
  have hf : aVal fresh + before fR w=0 :=
    nativeKellerMixedBarExteriorTotalRightBUnaryLastExterior_pure21 F a b n i o x z v e
  calc
    _ = ((newValues.map aVal).sum+(old.map bVal).sum)+before fR w :=
      congrArg (fun V => V+before fR w) (congrArg₂ (fun V W => V+W)
        (congrArg List.sum hAfter) (congrArg List.sum hBefore))
    _ = ((-((old.map bVal).sum)+aVal fresh)+(old.map bVal).sum)+before fR w :=
      congrArg (fun V => (V+(old.map bVal).sum)+before fR w) hs
    _ = (aVal fresh+(-((old.map bVal).sum)+(old.map bVal).sum))+before fR w := by ac_rfl
    _ = _ := by rw [neg_add_cancel,add_zero,hf]

theorem nativeKellerMixedBarExteriorTotalRightBUnary_cancel21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (w : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b i.inner i.leftDegree i.rightDegree
    let fR := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s w))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorRightExtraIndex21 b K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorRightExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear w))
    ((nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b (n-1) iH).map evalAfter).sum+
    ((nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b n i).map evalBefore).sum+
      evalBefore fR=0 := by
  intro iH s fR evalAfter evalBefore
  let cAfter := nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b (n-1) iH
  let cBefore := nativeKellerMixedBarExteriorTotalBUnaryFaces21 F a b n i
  let after := totalRightBUnaryAfter21 F a b n i
  let before := totalRightBUnaryBefore21 F a b n i
  let m := (cAfter.map after).sum+(cBefore.map before).sum+before fR
  have h : m=0 := by
    apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i m 0
    intro o A z v e
    let x := nativeHochPureTensor31 (L:=L) i.inner.aPrefix A
    let w' := nativeKellerMixedBarExteriorBValuePure21 F a b i.inner i.leftDegree i.rightDegree o x z v e
    change m w'=0
    change ((cAfter.map after).sum) w'+((cBefore.map before).sum) w'+before fR w'=0
    rw [totalRightBUnary_sumApply21 cAfter after w',totalRightBUnary_sumApply21 cBefore before w']
    exact totalRightBUnary_pureCancel21 F a b n i o x z v e
  have hm : m w=0 := LinearMap.congr_fun h w
  change ((cAfter.map after).sum) w+((cBefore.map before).sum) w+before fR w=0 at hm
  rw [totalRightBUnary_sumApply21 cAfter after w,totalRightBUnary_sumApply21 cBefore before w] at hm
  exact hm

#print axioms nativeKellerMixedBarExteriorTotalRightBUnary_cancel21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
