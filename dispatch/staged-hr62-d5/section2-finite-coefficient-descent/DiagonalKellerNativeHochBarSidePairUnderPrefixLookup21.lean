import HigherReconstruction.DiagonalKellerNativeHochBarSidePairUnderPrefixRead21

/-! Read an actual numbered native pair as a dependent tuple. The
number is the occurrence in the original site list; equal-valued
faces are not identified. Adding a literal prefix moves that number
by its length and the coefficient phase by its suspended degree. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable (N : Table.{u,max u v,w} k S)

def nativeKellerSidePairTupleReadAt21 {x y : S} (d : ℤ) (j : ℕ)
    (u : Σ Q : NativeHochShape31 S x y, nativeHochTuple31 N Q) :
    Option (Σ Q : NativeHochShape31 S x y, nativeHochTuple31 N Q) :=
  (nativeKellerSidePairSites21 u.1)[j]?.map (fun J =>
    ⟨(nativeKellerSidePairFace21 N J d).target,nativeKellerSidePairTuples21 N J d u.2⟩)

def nativeKellerSidePairPrefixTuple21 {x a y : S} (v : NativeHochShape31 S a y)
    (w : nativeHochTuple31 N v) (u : Σ Q : NativeHochShape31 S x a, nativeHochTuple31 N Q) :
    Σ Q : NativeHochShape31 S x y, nativeHochTuple31 N Q :=
  ⟨nativeHochShapeAppend31 v u.1,nativeHochTupleAppend31 (L:=N) v u.1 w u.2⟩

theorem nativeKellerSidePairSites_underPrefix_get21 {x a y : S}
    (v : NativeHochShape31 S a y) (s : NativeHochShape31 S x a)
    (h : 0<nativeHochLength31 s) (j : ℕ) :
    (nativeKellerSidePairSites21 (nativeHochShapeAppend31 v s))[nativeHochLength31 v+j]? =
      (nativeKellerSidePairSites21 s)[j]?.map (nativeKellerSidePairUnderPrefix21 v) := by
  obtain ⟨pre,hpre,hs⟩ := nativeKellerSidePairSites_underPrefix_order21 v s h
  rw [hs,←hpre,List.getElem?_append_right (show pre.length≤pre.length+j by omega)]
  have hdrop : (pre.length+j)-pre.length=j := by omega
  rw [hdrop,List.getElem?_map]

theorem nativeKellerSidePairTupleReadAt_underPrefix21 {x a y : S}
    (v : NativeHochShape31 S a y) (s : NativeHochShape31 S x a)
    (h : 0<nativeHochLength31 s) (w : nativeHochTuple31 N v) (t : nativeHochTuple31 N s)
    (d : ℤ) (j : ℕ) :
    nativeKellerSidePairTupleReadAt21 N d (nativeHochLength31 v+j)
      (nativeKellerSidePairPrefixTuple21 N v w ⟨s,t⟩) =
    (nativeKellerSidePairTupleReadAt21 N (d+nativeHochDeg31 v) j ⟨s,t⟩).map
      (nativeKellerSidePairPrefixTuple21 N v w) := by
  let readFull (J : NativeKellerSidePairSite21 (nativeHochShapeAppend31 v s)) :
      Σ Q : NativeHochShape31 S x y, nativeHochTuple31 N Q :=
    ⟨(nativeKellerSidePairFace21 N J d).target,
      nativeKellerSidePairTuples21 N J d (nativeHochTupleAppend31 (L:=N) v s w t)⟩
  let readShort (J : NativeKellerSidePairSite21 s) :
      Σ Q : NativeHochShape31 S x a, nativeHochTuple31 N Q :=
    ⟨(nativeKellerSidePairFace21 N J (d+nativeHochDeg31 v)).target,
      nativeKellerSidePairTuples21 N J (d+nativeHochDeg31 v) t⟩
  change ((nativeKellerSidePairSites21 (nativeHochShapeAppend31 v s))[nativeHochLength31 v+j]?).map readFull =
    (((nativeKellerSidePairSites21 s)[j]?).map readShort).map (nativeKellerSidePairPrefixTuple21 N v w)
  rw [nativeKellerSidePairSites_underPrefix_get21 v s h j]
  cases (nativeKellerSidePairSites21 s)[j]? with
  | none => rfl
  | some J => exact congrArg Option.some (nativeKellerSidePairUnderPrefix_tuple21 N v J t w d)

#print axioms nativeKellerSidePairSites_underPrefix_get21
#print axioms nativeKellerSidePairTupleReadAt_underPrefix21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
