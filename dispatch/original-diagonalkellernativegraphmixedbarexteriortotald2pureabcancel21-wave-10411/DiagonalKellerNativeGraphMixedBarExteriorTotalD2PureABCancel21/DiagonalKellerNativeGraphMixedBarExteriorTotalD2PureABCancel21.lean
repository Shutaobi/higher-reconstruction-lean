import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalInsideABDisjointRosters21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalInsideABDisjointD2Cross21

/-! Sum all genuinely disjoint pure A versus pure B ordered pairs.
The second lists are the actual unary/merge interleavings at the
respective native successors. Both pure families are kept in their
original order, with the sign change furnished by the exact B roster
identity. No assertion is made about the other D² regions. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem pureAB_sumZero21 {X Z : Type*} [AddCommMonoid Z] (xs : List X) :
    (xs.map (fun _ => (0:Z))).sum=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,add_zero]

private theorem pureAB_sumAdd21 {X Z : Type*} [AddCommMonoid Z]
    (xs : List X) (f g : X → Z) :
    (xs.map (fun x => f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,zero_add]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact add_add_add_comm _ _ _ _

private theorem pureAB_oppositeSum21 {X Y Z : Type*} [AddCommMonoid Z]
    (xs : List X) (ys : List Y) (f g : X → Y → Z) (hz : ∀ x y, f x y+g x y=0) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum+
      (ys.map (fun y => (xs.map (fun x => g x y)).sum)).sum=0 := by
  induction xs with
  | nil =>
    change 0+(ys.map (fun _ => (0:Z))).sum=0
    rw [zero_add,pureAB_sumZero21]
  | cons x xs ih =>
    have hrow : (ys.map (f x)).sum+(ys.map (g x)).sum=0 :=
      (pureAB_sumAdd21 ys (f x) (g x)).symm.trans
        ((congrArg List.sum (congrArg (List.map · ys) (funext (hz x)))).trans (pureAB_sumZero21 ys))
    change ((ys.map (f x)).sum+(xs.map (fun a => (ys.map (f a)).sum)).sum)+
      (ys.map (fun y => g x y+(xs.map (fun a => g a y)).sum)).sum=0
    rw [pureAB_sumAdd21 ys (g x) (fun y => (xs.map (fun a => g a y)).sum)]
    exact (add_add_add_comm _ _ _ _).trans
      ((congrArg₂ (fun v w => v+w) hrow ih).trans (add_zero (0:Z)))

private theorem pureAB_readMappedInterleave21 {X Y Z : Type*} [AddCommMonoid Z]
    (us ms : List X) (us' ms' : List Y) (lift : X → Y) (read : Y → Z)
    (hu : us'=us.map lift) (hm : ms'=ms.map lift) :
    ((nativeKellerOrderedInterleave21 us' ms').map read).sum =
      ((nativeKellerOrderedInterleave21 us ms).map (fun x => read (lift x))).sum := by
  calc
    _ = (us'.map read).sum+(ms'.map read).sum := nativeKellerOrderedInterleave_map_sum21 read us' ms'
    _ = (us.map (fun x => read (lift x))).sum+(ms.map (fun x => read (lift x))).sum :=
      congrArg₂ (fun x y => x+y)
        (congrArg List.sum ((congrArg (List.map read) hu).trans List.map_map))
        (congrArg List.sum ((congrArg (List.map read) hm).trans List.map_map))
    _ = _ := (nativeKellerOrderedInterleave_map_sum21 (fun x => read (lift x)) us ms).symm

theorem nativeKellerMixedBarExteriorTotalD2_pureAB_cancel21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let I := i.inner
    let au := nativeKellerBarSideUnaryFaces21 L I.aPrefix 0
    let am := nativeKellerBarSideMergeFaces21 L I.aPrefix 0
    let as := nativeKellerOrderedInterleave21 au am
    let d := nativeHochDeg31 I.aPrefix+I.middleDegree
    let bu := nativeKellerBarSideUnaryFaces21 M I.bSuffix d
    let bm := nativeKellerBarSideMergeFaces21 M I.bSuffix d
    let bs := nativeKellerOrderedInterleave21 bu bm
    let fA (A : NativeKellerBarSideFace21 L I.aPrefix) :=
      nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromA21 F I A)
    let fB (B : NativeKellerBarSideFace21 M I.bSuffix) :=
      nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromB21 F I B)
    let read (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
        (g : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f.target) :=
      nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x)
    let liftB (A : NativeKellerBarSideFace21 L I.aPrefix)
        (B : NativeKellerBarSideFace21 M (fA A).target.inner.bSuffix) :=
      nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) (fA A).target
        (nativeKellerMixedInternalFaceFromB21 F (fA A).target.inner B)
    let liftA (B : NativeKellerBarSideFace21 M I.bSuffix)
        (A : NativeKellerBarSideFace21 L (fB B).target.inner.aPrefix) :=
      nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) (fB B).target
        (nativeKellerMixedInternalFaceFromA21 F (fB B).target.inner A)
    let outA (A : NativeKellerBarSideFace21 L I.aPrefix) :=
      let J := (fA A).target.inner
      let d' := nativeHochDeg31 J.aPrefix+J.middleDegree
      ((nativeKellerOrderedInterleave21 ((nativeKellerBarSideUnaryFaces21 M J.bSuffix d').map (liftB A))
        ((nativeKellerBarSideMergeFaces21 M J.bSuffix d').map (liftB A))).map (read (fA A))).sum
    let outB (B : NativeKellerBarSideFace21 M I.bSuffix) :=
      let J := (fB B).target.inner
      ((nativeKellerOrderedInterleave21 ((nativeKellerBarSideUnaryFaces21 L J.aPrefix 0).map (liftA B))
        ((nativeKellerBarSideMergeFaces21 L J.aPrefix 0).map (liftA B))).map (read (fB B))).sum
    (as.map outA).sum+(bs.map outB).sum=0 := by
  intro I au am as d bu bm bs fA fB read liftB liftA outA outB
  let valAB (A : NativeKellerBarSideFace21 L I.aPrefix) (B : NativeKellerBarSideFace21 M I.bSuffix) :=
    read (fA A) (liftB A (nativeKellerBarSideFaceTwist21 M 1 B))
  let valBA (A : NativeKellerBarSideFace21 L I.aPrefix) (B : NativeKellerBarSideFace21 M I.bSuffix) :=
    read (fB B) (liftA B A)
  have hA (A : NativeKellerBarSideFace21 L I.aPrefix) :
      outA A=(bs.map (valAB A)).sum := by
    let J := (fA A).target.inner
    let d' := nativeHochDeg31 J.aPrefix+J.middleDegree
    let ua := (nativeKellerBarSideUnaryFaces21 M J.bSuffix d').map (liftB A)
    let ma := (nativeKellerBarSideMergeFaces21 M J.bSuffix d').map (liftB A)
    let step := fun B : NativeKellerBarSideFace21 M I.bSuffix =>
      liftB A (nativeKellerBarSideFaceTwist21 M 1 B)
    obtain ⟨hu,hm⟩ := nativeKellerMixedBarExteriorTotalInsideAB_BafterA_rosters21 F a b n i A
    exact pureAB_readMappedInterleave21 bu bm ua ma step (read (fA A)) hu hm
  have hB (B : NativeKellerBarSideFace21 M I.bSuffix) :
      outB B=(as.map (fun A => valBA A B)).sum := by
    let J := (fB B).target.inner
    let ub := (nativeKellerBarSideUnaryFaces21 L J.aPrefix 0).map (liftA B)
    let mb := (nativeKellerBarSideMergeFaces21 L J.aPrefix 0).map (liftA B)
    obtain ⟨hu,hm⟩ := nativeKellerMixedBarExteriorTotalInsideAB_AafterB_rosters21 F a b n i B
    exact pureAB_readMappedInterleave21 au am ub mb (liftA B) (read (fB B)) hu hm
  have hz (A : NativeKellerBarSideFace21 L I.aPrefix) (B : NativeKellerBarSideFace21 M I.bSuffix) :
      valAB A B+valBA A B=0 := by
    simpa only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.zero_apply] using
      LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalInsideAB_disjointCross21 F a b n i A B) x
  exact (congrArg₂ (fun v w => v+w)
      (congrArg List.sum (congrArg (List.map · as) (funext hA)))
      (congrArg List.sum (congrArg (List.map · bs) (funext hB)))).trans
    (pureAB_oppositeSum21 as bs valAB valBA hz)

#print axioms nativeKellerMixedBarExteriorTotalD2_pureAB_cancel21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
