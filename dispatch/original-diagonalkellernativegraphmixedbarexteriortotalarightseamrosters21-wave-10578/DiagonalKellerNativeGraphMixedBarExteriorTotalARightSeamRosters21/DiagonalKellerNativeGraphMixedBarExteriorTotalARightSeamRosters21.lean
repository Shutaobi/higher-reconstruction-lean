import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalPureFacePartition21

/-! A positional partition of the literal Total roster for excising
the disjoint pure-A/right-seam sector. The pure A piece is one map
of the original interleaved side list, before the A/P seam and the
middle unary. The two seam regions are not identified. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarPureASides21 {c a₁ : S} (v : NativeHochShape31 S c a₁) :
    List (NativeKellerBarSideFace21 L v) :=
  nativeKellerOrderedInterleave21 (nativeKellerBarSideUnaryFaces21 L v 0)
    (nativeKellerBarSideMergeFaces21 L v 0)

def nativeKellerMixedBarExteriorTotalBeforePureA21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
  nativeKellerMixedBarExteriorTotalLeftD21 F a b n i ::
    nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i

def nativeKellerMixedBarExteriorTotalPureABlock21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
  (nativeKellerMixedBarPureASides21 (L:=L) i.inner.aPrefix).map (fun A =>
    nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromA21 F i.inner A))

def nativeKellerMixedBarExteriorTotalBetweenAAndRightSeam21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
  let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
  (nativeKellerMixedLeftSeamFaces21 F i.inner).map lift ++
    [lift (nativeKellerMixedInternalFaceMiddleD21 F i.inner)]

def nativeKellerMixedBarExteriorTotalRightSeamBlock21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
  (nativeKellerMixedRightSeamFaces21 F i.inner).map
    (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i)

def nativeKellerMixedBarExteriorTotalAfterRightSeam21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
  let I := i.inner
  let liftB := nativeKellerMixedInternalFaceFromB21 F I
  let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
  let d := nativeHochDeg31 I.aPrefix+I.middleDegree
  let bb := nativeKellerOrderedInterleave21
    ((nativeKellerBarSideUnaryFaces21 M I.bSuffix d).map liftB)
    ((nativeKellerBarSideMergeFaces21 M I.bSuffix d).map liftB)
  bb.map lift ++ (nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i ++
    [nativeKellerMixedBarExteriorTotalRightD21 F a b n i])

private theorem nativeARightSeam_interleave_map21 {X Y : Type*}
    (f : X → Y) (us ms : List X) :
    (nativeKellerOrderedInterleave21 us ms).map f =
      nativeKellerOrderedInterleave21 (us.map f) (ms.map f) := by
  induction us generalizing ms with
  | nil => rfl
  | cons u us ih =>
    cases ms with
    | nil => rfl
    | cons m ms =>
      change f u::f m::(nativeKellerOrderedInterleave21 us ms).map f =
        f u::f m::nativeKellerOrderedInterleave21 (us.map f) (ms.map f)
      exact congrArg (fun ls => f u::f m::ls) (ih ms)

theorem nativeKellerMixedBarExteriorTotalFaces_splitARightSeam21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    nativeKellerMixedBarExteriorTotalFaces21 F a b n i =
      nativeKellerMixedBarExteriorTotalBeforePureA21 F a b n i ++
        (nativeKellerMixedBarExteriorTotalPureABlock21 F a b n i ++
          (nativeKellerMixedBarExteriorTotalBetweenAAndRightSeam21 F a b n i ++
            (nativeKellerMixedBarExteriorTotalRightSeamBlock21 F a b n i ++
              nativeKellerMixedBarExteriorTotalAfterRightSeam21 F a b n i))) := by
  let I := i.inner
  let liftA := nativeKellerMixedInternalFaceFromA21 F I
  let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
  let au := nativeKellerBarSideUnaryFaces21 L I.aPrefix 0
  let am := nativeKellerBarSideMergeFaces21 L I.aPrefix 0
  have hA : nativeKellerMixedBarExteriorTotalPureABlock21 F a b n i =
      (nativeKellerOrderedInterleave21 (au.map liftA) (am.map liftA)).map lift := by
    have h := congrArg (List.map lift) (nativeARightSeam_interleave_map21 liftA au am)
    simpa only [nativeKellerMixedBarExteriorTotalPureABlock21,nativeKellerMixedBarPureASides21,List.map_map] using h
  rw [hA]
  simpa only [nativeKellerMixedBarExteriorTotalBeforePureA21,nativeKellerMixedBarExteriorTotalBetweenAAndRightSeam21,
    nativeKellerMixedBarExteriorTotalRightSeamBlock21,nativeKellerMixedBarExteriorTotalAfterRightSeam21,
    List.append_assoc] using (nativeKellerMixedBarExteriorTotalFaces_pureAndSeamPartition21 F a b n i)

#print axioms nativeKellerMixedBarExteriorTotalFaces_splitARightSeam21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
