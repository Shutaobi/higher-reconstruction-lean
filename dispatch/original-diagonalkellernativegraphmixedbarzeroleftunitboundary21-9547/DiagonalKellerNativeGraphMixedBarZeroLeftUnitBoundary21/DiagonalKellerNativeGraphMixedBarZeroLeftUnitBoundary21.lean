import HigherReconstruction.DiagonalKellerNativeGraphMixedBarLeftOneFaces21

/-! Insert the original left exterior identity in one arity-(1,0)
cell. Its true exterior-minus-seam boundary moves the old exterior
A-arrow onto the original graph slot. No positive-arity contraction
or comparison with a localized model is assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarZeroLeftUnitSeedIndex21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) :
    NativeKellerMixedBarZeroIndex21 S T i.innerDegree :=
  ⟨a,i.cutB,0,i.middleDegree,i.rightDegree,i.innerDegree,i.inner_eq,zero_add _⟩

def nativeKellerMixedBarZeroLeftUnitOutputIndex21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) :
    NativeKellerMixedBarZeroIndex21 S T n :=
  ⟨a,i.cutB,0,i.leftDegree+i.middleDegree,i.rightDegree,n,
    by have hi := i.inner_eq; have ho := i.outer_eq; omega,zero_add n⟩

def nativeKellerMixedBarZeroLeftUnitNormalized21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n)
    (uA : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree)
    (uB : (M.hom b i.cutB).X i.rightDegree) : NativeKellerMixedBarZero21 F a b n :=
  nativeKellerMixedBarZeroPure21 F a b n (nativeKellerMixedBarZeroLeftUnitOutputIndex21 a i)
    (L.id a) (times F (A:=Sum.inr i.cutB) (B:=Sum.inl i.cutA) (C:=Sum.inl a)
      (rfl : i.leftDegree+i.middleDegree=i.leftDegree+i.middleDegree) uA x) uB

private theorem zeroPure_read_heq21 {n m : ℤ} (e : n=m)
    (i : NativeKellerMixedBarZeroIndex21 S T n) (j : NativeKellerMixedBarZeroIndex21 S T m)
    (hA : i.cutA=j.cutA) (hB : i.cutB=j.cutB)
    (hL : i.leftDegree=j.leftDegree) (hM : i.middleDegree=j.middleDegree)
    (hR : i.rightDegree=j.rightDegree)
    {uA : (L.hom i.cutA a).X i.leftDegree} {uA' : (L.hom j.cutA a).X j.leftDegree}
    {x : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree}
    {x' : (M.hom j.cutB (F.obj j.cutA)).X j.middleDegree}
    {uB : (M.hom b i.cutB).X i.rightDegree} {uB' : (M.hom b j.cutB).X j.rightDegree}
    (huA : HEq uA uA') (hx : HEq x x') (huB : HEq uB uB') :
    HEq (nativeKellerMixedBarZeroPure21 F a b n i uA x uB)
      (nativeKellerMixedBarZeroPure21 F a b m j uA' x' uB') := by
  cases e
  rcases i with ⟨a₀,b₀,l₀,m₀,r₀,q₀,hi,ho⟩
  rcases j with ⟨a₁,b₁,l₁,m₁,r₁,q₁,hi',ho'⟩
  change a₀=a₁ at hA
  change b₀=b₁ at hB
  change l₀=l₁ at hL
  change m₀=m₁ at hM
  change r₀=r₁ at hR
  cases hA
  cases hB
  cases hL
  cases hM
  cases hR
  have hq : q₀=q₁ := hi.symm.trans hi'
  cases hq
  have huA' := eq_of_heq huA
  have hx' := eq_of_heq hx
  have huB' := eq_of_heq huB
  cases huA'
  cases hx'
  cases huB'
  rfl

private theorem leftUnit_times_heq21 {c : S} (p q : ℤ) (e : 0+p=q)
    (v : (L.hom c a).X p) :
    HEq (times F (A:=Sum.inl c) (B:=Sum.inl a) (C:=Sum.inl a) e (L.id a) v) v := by
  have h : q=p := e.symm.trans (zero_add p)
  cases h
  exact heq_of_eq ((Table.Graph.unit F (s:=Sum.inl c) (t:=Sum.inl a) v).1)

private theorem zeroLeftUnit_castSub21 (V : ℤ → Type*) [sv : ∀ i, Sub (V i)]
    {i j : ℤ} (e : i=j) (x y : V i) :
    cast (congrArg V e) (x-y)=cast (congrArg V e) x-cast (congrArg V e) y := by
  cases e
  rfl

theorem nativeKellerMixedBarZeroLeftUnit_boundary21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n)
    (uA : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree)
    (uB : (M.hom b i.cutB).X i.rightDegree) :
    cast (congrArg (NativeKellerMixedBarZero21 F a b) ((add_comm i.innerDegree i.leftDegree).trans i.outer_eq))
        (nativeKellerMixedBarLeftOneBoundary21 F a b (nativeKellerMixedBarZeroLeftUnitSeedIndex21 a i)
          i.cutA i.leftDegree (L.id a) uA x uB) =
      nativeKellerMixedBarZeroPure21 F a b n i uA x uB -
        nativeKellerMixedBarZeroLeftUnitNormalized21 F a b n i uA x uB := by
  let V := NativeKellerMixedBarZero21 F a b
  let e := (add_comm i.innerDegree i.leftDegree).trans i.outer_eq
  let s := nativeKellerMixedBarZeroLeftUnitSeedIndex21 a i
  let j := nativeKellerMixedBarZeroLeftUnitOutputIndex21 a i
  let u := times F (A:=Sum.inl i.cutA) (B:=Sum.inl a) (C:=Sum.inl a)
    (rfl : 0+i.leftDegree=0+i.leftDegree) (L.id a) uA
  let y := times F (A:=Sum.inr i.cutB) (B:=Sum.inl i.cutA) (C:=Sum.inl a)
    (rfl : i.leftDegree+i.middleDegree=i.leftDegree+i.middleDegree) uA x
  let outer := nativeKellerMixedBarLeftOneOuterFace21 F a b s i.cutA i.leftDegree (L.id a) uA x uB
  let seam := nativeKellerMixedBarLeftOneSeamFace21 F a b s i.cutA i.leftDegree (L.id a) uA x uB
  have hOuter : HEq outer (nativeKellerMixedBarZeroPure21 F a b n i uA x uB) :=
    zeroPure_read_heq21 F a b e (s.leftOneOuter i.cutA i.leftDegree) i
      rfl rfl (zero_add i.leftDegree) rfl rfl (uA:=u)
      (leftUnit_times_heq21 F a i.leftDegree (0+i.leftDegree) rfl uA) HEq.rfl HEq.rfl
  have hSeam : HEq seam (nativeKellerMixedBarZeroPure21 F a b n j (L.id a) y uB) :=
    zeroPure_read_heq21 F a b e (s.leftOneSeam i.leftDegree) j
      rfl rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl
  have h₁ : cast (congrArg V e) outer=nativeKellerMixedBarZeroPure21 F a b n i uA x uB :=
    eq_of_heq ((cast_heq (congrArg V e) outer).trans hOuter)
  have h₂ : cast (congrArg V e) seam=nativeKellerMixedBarZeroLeftUnitNormalized21 F a b n i uA x uB :=
    eq_of_heq ((cast_heq (congrArg V e) seam).trans hSeam)
  change cast (congrArg V e) (outer-seam) = _
  exact (zeroLeftUnit_castSub21 V (sv:=fun _ => inferInstance) e outer seam).trans
    (congrArg₂ (fun z z' : V n => z-z') h₁ h₂)

#print axioms nativeKellerMixedBarZeroLeftUnitNormalized21
#print axioms nativeKellerMixedBarZeroLeftUnit_boundary21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
