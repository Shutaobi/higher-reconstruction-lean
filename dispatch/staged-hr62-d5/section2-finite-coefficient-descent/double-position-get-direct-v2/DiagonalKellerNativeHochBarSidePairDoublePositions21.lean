import HigherReconstruction.DiagonalKellerNativeHochBarSideFaceArity21

/-! The two orders of removing distinct native side separators.
Each member is indexed by the *actual* pair list of the source and
by the *actual* pair list of the first face's target. This records
multiplicity and does not require an equality of any two face maps. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe u v w
variable {k : Type u} [Field k] {S : Type w}

def nativeKellerSidePairSiteAt21 {x y : S} {s : NativeHochShape31 S x y}
    (i : Fin (nativeKellerSidePairSites21 s).length) : NativeKellerSidePairSite21 s :=
  (nativeKellerSidePairSites21 s).get i

theorem nativeKellerSidePairSites_getAt21 {x y : S} {s : NativeHochShape31 S x y}
    (i : Fin (nativeKellerSidePairSites21 s).length) :
    (nativeKellerSidePairSites21 s)[i.val]?=some (nativeKellerSidePairSiteAt21 i) := by
  exact getElem?_pos (nativeKellerSidePairSites21 s) i.val i.isLt

def nativeKellerSidePairIndexedFace21 (N : Table.{u,max u v,w} k S)
    {x y : S} {s : NativeHochShape31 S x y} (d : ℤ)
    (i : Fin (nativeKellerSidePairSites21 s).length) : NativeKellerBarSideFace21 N s :=
  nativeKellerSidePairFace21 N (nativeKellerSidePairSiteAt21 i) d

abbrev NativeKellerSidePairDoublePosition21 (N : Table.{u,max u v,w} k S)
    {x y : S} (s : NativeHochShape31 S x y) (d : ℤ) :=
  Σ i : Fin (nativeKellerSidePairSites21 s).length,
    Fin (nativeKellerSidePairSites21 (nativeKellerSidePairIndexedFace21 N d i).target).length

theorem nativeKellerSidePairSites_count21 (N : Table.{u,max u v,w} k S)
    {x y : S} (s : NativeHochShape31 S x y) :
    (nativeKellerSidePairSites21 s).length = nativeHochLength31 s-1 := by
  have h := congrArg List.length (nativeKellerSidePairSites_faces21 N s 0)
  rw [List.length_map,nativeKellerBarSideMergeFaces_count21] at h
  exact h

theorem nativeKellerSidePairIndexedFace_count21 (N : Table.{u,max u v,w} k S)
    {x y : S} {s : NativeHochShape31 S x y} (d : ℤ)
    (i : Fin (nativeKellerSidePairSites21 s).length) :
    (nativeKellerSidePairSites21 (nativeKellerSidePairIndexedFace21 N d i).target).length+1 =
      (nativeKellerSidePairSites21 s).length := by
  let t := (nativeKellerSidePairIndexedFace21 N d i).target
  have hT : nativeHochLength31 t+1=nativeHochLength31 s :=
    nativeKellerSidePairFace_arity21 N (nativeKellerSidePairSiteAt21 i) d
  have hS := nativeKellerSidePairSites_count21 N s
  have hZ := nativeKellerSidePairSites_count21 N t
  have hi := i.isLt
  change (nativeKellerSidePairSites21 t).length+1=(nativeKellerSidePairSites21 s).length
  omega

def nativeKellerSidePairSwapIndices21 (i j : ℕ) : ℕ × ℕ :=
  if j<i then (j,i-1) else (j+1,i)

private theorem nativeKellerSidePairSwapIndices_bounds21 (m i j : ℕ)
    (hi : i<m) (hj : j+1<m) :
    let z := nativeKellerSidePairSwapIndices21 i j
    z.1<m ∧ z.2+1<m := by
  intro z
  by_cases h : j<i
  · have hz : z=(j,i-1) := if_pos h
    rw [hz]
    exact ⟨by omega,by omega⟩
  · have hz : z=(j+1,i) := if_neg h
    rw [hz]
    exact ⟨hj,by omega⟩

private theorem nativeKellerSidePairSwapIndices_twice21 (i j : ℕ) :
    let z := nativeKellerSidePairSwapIndices21 i j
    nativeKellerSidePairSwapIndices21 z.1 z.2 = (i,j) := by
  intro z
  by_cases h : j<i
  · have hz : z=(j,i-1) := if_pos h
    rw [hz]
    change (if i-1<j then (i-1,j-1) else (i-1+1,j))=(i,j)
    rw [if_neg (show ¬i-1<j by omega),show i-1+1=i by omega]
  · have hz : z=(j+1,i) := if_neg h
    rw [hz]
    change (if i<j+1 then (i,j+1-1) else (i+1,j+1))=(i,j)
    rw [if_pos (show i<j+1 by omega),show j+1-1=j by omega]

def nativeKellerSidePairDoubleSwap21 (N : Table.{u,max u v,w} k S)
    {x y : S} {s : NativeHochShape31 S x y} (d : ℤ)
    (q : NativeKellerSidePairDoublePosition21 N s d) : NativeKellerSidePairDoublePosition21 N s d :=
  let m := (nativeKellerSidePairSites21 s).length
  let z := nativeKellerSidePairSwapIndices21 q.1.val q.2.val
  have hq : q.2.val+1<m := by
    have hcount := nativeKellerSidePairIndexedFace_count21 N d q.1
    have hsecond := q.2.isLt
    change q.2.val+1<(nativeKellerSidePairSites21 s).length
    omega
  have hz := nativeKellerSidePairSwapIndices_bounds21 m q.1.val q.2.val q.1.isLt hq
  let i : Fin m := ⟨z.1,hz.1⟩
  ⟨i,⟨z.2,by
    have ht := nativeKellerSidePairIndexedFace_count21 N d i
    have hj := hz.2
    change z.2+1<(nativeKellerSidePairSites21 s).length at hj
    omega⟩⟩

theorem nativeKellerSidePairDoubleSwap_rank21 (N : Table.{u,max u v,w} k S)
    {x y : S} {s : NativeHochShape31 S x y} (d : ℤ)
    (q : NativeKellerSidePairDoublePosition21 N s d) :
    let z := nativeKellerSidePairDoubleSwap21 N d q
    (z.1.val,z.2.val)=nativeKellerSidePairSwapIndices21 q.1.val q.2.val := rfl

private theorem nativeKellerSidePairDoublePosition_ext21 (N : Table.{u,max u v,w} k S)
    {x y : S} {s : NativeHochShape31 S x y} {d : ℤ}
    {q q' : NativeKellerSidePairDoublePosition21 N s d}
    (h : (q.1.val,q.2.val)=(q'.1.val,q'.2.val)) : q=q' := by
  rcases q with ⟨i,j⟩
  rcases q' with ⟨i',j'⟩
  have hi : i=i' := Fin.ext (congrArg Prod.fst h)
  subst i'
  have hj : j=j' := Fin.ext (congrArg Prod.snd h)
  subst j'
  rfl

theorem nativeKellerSidePairDoubleSwap_twice21 (N : Table.{u,max u v,w} k S)
    {x y : S} {s : NativeHochShape31 S x y} (d : ℤ)
    (q : NativeKellerSidePairDoublePosition21 N s d) :
    nativeKellerSidePairDoubleSwap21 N d (nativeKellerSidePairDoubleSwap21 N d q)=q := by
  apply nativeKellerSidePairDoublePosition_ext21 N
  exact nativeKellerSidePairSwapIndices_twice21 q.1.val q.2.val

theorem nativeKellerSidePairDoubleSwap_noFixed21 (N : Table.{u,max u v,w} k S)
    {x y : S} {s : NativeHochShape31 S x y} (d : ℤ)
    (q : NativeKellerSidePairDoublePosition21 N s d) :
    nativeKellerSidePairDoubleSwap21 N d q≠q := by
  intro h
  have hz := congrArg (fun z : NativeKellerSidePairDoublePosition21 N s d => z.1.val) h
  change (nativeKellerSidePairSwapIndices21 q.1.val q.2.val).1=q.1.val at hz
  by_cases hb : q.2.val<q.1.val
  · rw [nativeKellerSidePairSwapIndices21,if_pos hb] at hz
    change q.2.val=q.1.val at hz
    omega
  · rw [nativeKellerSidePairSwapIndices21,if_neg hb] at hz
    change q.2.val+1=q.1.val at hz
    omega

#print axioms nativeKellerSidePairSites_getAt21
#print axioms nativeKellerSidePairIndexedFace_count21
#print axioms nativeKellerSidePairDoubleSwap_rank21
#print axioms nativeKellerSidePairDoubleSwap_twice21
#print axioms nativeKellerSidePairDoubleSwap_noFixed21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
