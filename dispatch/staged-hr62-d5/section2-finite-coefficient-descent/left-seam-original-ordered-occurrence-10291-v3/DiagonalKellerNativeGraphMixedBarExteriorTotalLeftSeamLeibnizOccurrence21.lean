import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeHochBarSideUnaryLast21

/-! Locate the left incident Leibniz triple in the actual full exterior
face list. Unlike membership in a list of maps, the ordered split
preserves the one occurrence of each of the three faces selected by
this position, even when other occurrences have the same value. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem leftSeamOccurrence_interleaveSnoc21 {X : Type*}
    (u v : X) (us vs : List X) (h : us.length=vs.length) :
    nativeKellerOrderedInterleave21 (us++[u]) (vs++[v]) =
      nativeKellerOrderedInterleave21 us vs++[u,v] := by
  induction us generalizing vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases vs with
    | nil => simp at h
    | cons y ys =>
      have e : xs.length=ys.length := by
        simp only [List.length_cons] at h
        omega
      change x::y::nativeKellerOrderedInterleave21 (xs++[u]) (ys++[v]) =
        x::y::(nativeKellerOrderedInterleave21 xs ys++[u,v])
      exact congrArg (fun l => x::y::l) (ih ys e)

private theorem leftSeamOccurrence_unarySnoc21
    (N : Table.{u,max u v,w} k S) {c x : S}
    (s : NativeHochShape31 S c x) (z : S) (p : ℤ) : ∀ d : ℤ,
    ∃ us : List (NativeKellerBarSideFace21 N
        (nativeHochShapeAppend31 s (.cons (z:=c) p (.nil z)))),
      nativeKellerBarSideUnaryFaces21 N
        (nativeHochShapeAppend31 s (.cons (z:=c) p (.nil z))) d =
      us++[nativeKellerSideUnaryLast21 N s z p d] := by
  induction s with
  | nil =>
    intro d
    exact ⟨[],rfl⟩
  | @cons y x q s ih =>
    intro d
    obtain ⟨us,hu⟩ := ih (d+(q-1))
    let W := nativeHochShapeAppend31 s (.cons (z:=c) p (.nil z))
    let pre : NativeKellerBarSideFace21 N W → NativeKellerBarSideFace21 N (.cons (z:=x) q W) :=
      nativeKellerBarSideFacePrepend21 N (z:=x) q
    let head := nativeKellerBarSideUnaryHead21 N (z:=x) W d q
    refine ⟨head::us.map pre,?_⟩
    change nativeKellerBarSideUnaryFaces21 N (.cons (z:=x) q W) d =
      (head::us.map pre)++[pre (nativeKellerSideUnaryLast21 N s z p (d+(q-1)))]
    rw [nativeKellerBarSideUnaryFaces_cons21,hu,List.map_append,List.map_cons,List.map_nil,List.cons_append]

theorem nativeKellerMixedBarExteriorTotalFaces_leftSeamLeibniz_order21
    {n : ℤ} {a₀ a₁ a₂ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁)
    (j p m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨a₀,b₁,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,vB⟩ :
        NativeGraphKellerIndex21 b₀ a₂) j r=n) :
    let I : NativeGraphKellerIndex21 b₀ a₂ :=
      ⟨a₀,b₁,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,vB⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,I,j,r,e⟩
    let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    let U := nativeKellerMixedInternalFaceFromA21 F I (nativeKellerSideUnaryLast21 L vA a₀ p 0)
    let H := nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p m
    let V := nativeKellerMixedInternalFaceMiddleD21 F I
    let phaseB := nativeHochDeg31 I.aPrefix+I.middleDegree
    let right := nativeKellerMixedRightSeamFaces21 F I ++ nativeKellerOrderedInterleave21
      ((nativeKellerBarSideUnaryFaces21 M I.bSuffix phaseB).map (nativeKellerMixedInternalFaceFromB21 F I))
      ((nativeKellerBarSideMergeFaces21 M I.bSuffix phaseB).map (nativeKellerMixedInternalFaceFromB21 F I))
    let lo := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i ::
      nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i
    let ro := nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i ++
      [nativeKellerMixedBarExteriorTotalRightD21 F a b n i]
    ∃ ps : List (NativeKellerMixedInternalFace21 F I),
      ps.length=2*(nativeHochLength31 I.aPrefix-1) ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b n i =
        (lo++ps.map lift)++(lift U::lift H::lift V::(right.map lift++ro)) := by
  intro I i lift U H V phaseB right lo ro
  let liftA := nativeKellerMixedInternalFaceFromA21 F I
  let au := (nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map liftA
  let am := (nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map liftA
  obtain ⟨us,hu⟩ := leftSeamOccurrence_unarySnoc21 L vA a₀ p 0
  let preU := us.map liftA
  have hAU : au=preU++[U] := by
    simpa only [List.map_append,List.map_cons,List.map_nil] using congrArg (List.map liftA) hu
  have hAUCount : au.length=nativeHochLength31 I.aPrefix := by
    change ((nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map liftA).length=_
    rw [List.length_map,nativeKellerBarSideUnaryFaces_count21]
  have hAMCount : am.length=nativeHochLength31 I.aPrefix-1 := by
    change ((nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map liftA).length=_
    rw [List.length_map,nativeKellerBarSideMergeFaces_count21]
  have eU : preU.length+1=nativeHochLength31 I.aPrefix := by
    have hAppend : (preU++[U]).length=preU.length+1 := by
      rw [List.length_append,List.length_singleton]
    exact ((congrArg List.length hAU).trans hAppend).symm.trans hAUCount
  have hlen : preU.length=am.length := by omega
  have hS : nativeKellerMixedLeftSeamFaces21 F I=[H] :=
    nativeKellerMixedLeftSeamFaces_append21 F vA vB p m
  let ps := nativeKellerOrderedInterleave21 preU am
  have hcount : ps.length=2*(nativeHochLength31 I.aPrefix-1) := by
    change (nativeKellerOrderedInterleave21 preU am).length=_
    calc
      _ = preU.length+am.length := nativeKellerOrderedInterleave_length21 preU am
      _ = _ := by omega
  have hInner : nativeKellerMixedInternalFaces21 F I=ps++(U::H::V::right) := by
    change nativeKellerOrderedInterleave21 au (am++nativeKellerMixedLeftSeamFaces21 F I) ++
      (V::right) = _
    calc
      _ = nativeKellerOrderedInterleave21 (preU++[U]) (am++[H]) ++ (V::right) :=
        congrArg₂ (fun xs ys => nativeKellerOrderedInterleave21 xs (am++ys) ++ (V::right)) hAU hS
      _ = (ps++[U,H])++(V::right) :=
        congrArg (fun xs => xs++(V::right)) (leftSeamOccurrence_interleaveSnoc21 U H preU am hlen)
      _ = _ := List.append_assoc ps [U,H] (V::right)
  have hInside : nativeKellerMixedBarExteriorTotalInteriorFaces21 F a b n i =
      ps.map lift++(lift U::lift H::lift V::right.map lift) := by
    simpa only [List.map_append,List.map_cons] using congrArg (List.map lift) hInner
  let inside := nativeKellerMixedBarExteriorTotalInteriorFaces21 F a b n i
  refine ⟨ps,hcount,?_⟩
  calc
    nativeKellerMixedBarExteriorTotalFaces21 F a b n i = lo++(inside++ro) := by
      simp only [nativeKellerMixedBarExteriorTotalFaces21,lo,inside,ro,List.cons_append,List.append_assoc]
    _ = lo++((ps.map lift++(lift U::lift H::lift V::right.map lift))++ro) :=
      congrArg (fun fs => lo++(fs++ro)) hInside
    _ = _ := by simp only [List.append_assoc,List.cons_append]

#print axioms nativeKellerMixedBarExteriorTotalFaces_leftSeamLeibniz_order21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
