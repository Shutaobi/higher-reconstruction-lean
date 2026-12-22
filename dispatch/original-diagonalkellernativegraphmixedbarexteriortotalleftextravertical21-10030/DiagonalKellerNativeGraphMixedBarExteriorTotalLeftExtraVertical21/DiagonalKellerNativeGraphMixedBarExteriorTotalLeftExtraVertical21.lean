import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! Actual left-extra vertical sector on the original exterior total.
The inserted A head is one of the original ordered internal faces.
Its contribution after the extra and the extra after the old left
exterior unary cancel in the same original degree. The new closed
exterior unit contributes zero. No other face is omitted by fiat. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorTotalGradeCast21 {n m : ℤ} (h : n=m) :
    NativeKellerMixedBarExteriorTotal21 F a b n →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b m := by
  cases h
  exact LinearMap.id

theorem nativeKellerMixedBarExteriorTotalGradeCast_put_read21 {n m : ℤ} (h : n=m)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalGradeCast21 F a b h (nativeKellerMixedBarExteriorTotalPut21 F a b n i x) =
      nativeKellerMixedBarExteriorTotalRead21 F a b m i.inner i.leftDegree i.rightDegree x := by
  cases h
  rcases i with ⟨b₀,a₁,I,j,r,e⟩
  exact (LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalRead_ofDegree21 F a b n I j r e) x).symm

def nativeKellerMixedBarExteriorLeftInsertedUnaryInner21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    NativeKellerMixedInternalFace21 F (nativeKellerMixedBarExteriorLeftExtraIndex21 a i).inner :=
  nativeKellerMixedInternalFaceFromA21 F (nativeKellerMixedBarExteriorLeftExtraIndex21 a i).inner
    (nativeKellerBarSideUnaryHead21 L (z:=a) i.inner.aPrefix 0 i.leftDegree)

def nativeKellerMixedBarExteriorTotalLeftInsertedUnary21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) (nativeKellerMixedBarExteriorLeftExtraIndex21 a i) :=
  nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) (nativeKellerMixedBarExteriorLeftExtraIndex21 a i)
    (nativeKellerMixedBarExteriorLeftInsertedUnaryInner21 F a n i)

private theorem totalLeftVertical_head_interleave_mem21 {X : Type*} (x : X) (xs ys : List X) :
    x ∈ nativeKellerOrderedInterleave21 (x::xs) ys := by
  cases ys with
  | nil => exact List.mem_cons.mpr (Or.inl rfl)
  | cons y ys => exact List.mem_cons.mpr (Or.inl rfl)

theorem nativeKellerMixedBarExteriorTotalLeftInsertedUnary_mem21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    nativeKellerMixedBarExteriorTotalLeftInsertedUnary21 F a b n i ∈
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n-1) (nativeKellerMixedBarExteriorLeftExtraIndex21 a i) := by
  let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
  let H := nativeKellerMixedBarExteriorLeftInsertedUnaryInner21 F a n i
  have hInner : H ∈ nativeKellerMixedInternalFaces21 F iH.inner := by
    unfold nativeKellerMixedInternalFaces21
    apply List.mem_append.mpr
    left
    change H ∈ nativeKellerOrderedInterleave21
      ((nativeKellerBarSideUnaryFaces21 L (.cons (z:=a) i.leftDegree i.inner.aPrefix) 0).map
        (nativeKellerMixedInternalFaceFromA21 F iH.inner)) _
    rw [nativeKellerBarSideUnaryFaces_cons21]
    exact totalLeftVertical_head_interleave_mem21 H _ _
  change nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) iH H ∈
    nativeKellerMixedBarExteriorTotalFaces21 F a b (n-1) iH
  unfold nativeKellerMixedBarExteriorTotalFaces21
  apply List.mem_cons.mpr
  right
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  exact List.mem_map.mpr ⟨H,hInner,rfl⟩

theorem nativeKellerMixedBarExteriorTotalLeftInsertedUnary_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let fU := nativeKellerMixedBarExteriorTotalLeftInsertedUnary21 F a b n i
    let fL := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner i.leftDegree i.rightDegree
    let c₁ := nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n-1)+1=n from by omega)
    let c₂ := nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n+1)-1=n from by omega)
    c₁ (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fU (s x))+
      c₂ (nativeKellerMixedBarExteriorTotalLeftExtra21 F a b (n+1)
        (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fL x))=0 := by
  intro fU fL s c₁ c₂
  let j := i.leftDegree
  let r := i.rightDegree
  let J := nativeGraphKellerIndexPrepend21 a (j+1) i.inner
  let read := nativeKellerMixedBarExteriorTotalRead21 F a b n J 0 r
  let s' := nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner (j+1) r
  have h₁ : c₁ (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fU (s x))=
      read (fU.linear (s x)) :=
    nativeKellerMixedBarExteriorTotalGradeCast_put_read21 F a b (by omega) fU.target (fU.linear (s x))
  have h₂ : c₂ (nativeKellerMixedBarExteriorTotalLeftExtra21 F a b (n+1)
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fL x))=read (s' (fL.linear x)) :=
    (congrArg c₂ (nativeKellerMixedBarExteriorTotalLeftExtra_put21 F a b (n+1) fL.target (fL.linear x))).trans
      (nativeKellerMixedBarExteriorTotalGradeCast_put_read21 F a b (by omega)
        (nativeKellerMixedBarExteriorLeftExtraIndex21 a fL.target) (s' (fL.linear x)))
  have hPair : fU.linear (s x)=-(s' (fL.linear x)) := by
    let d : NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a j i.inner) 0 r →ₗ[k]
        NativeKellerMixedBarExteriorCell21 F a b J 0 r :=
      nativeKellerMixedBarExteriorLeftInsertedD21 F a b i.inner j r
    change (twist (0 : ℤ) d) (s x)=-(s' (fL.linear x))
    simp only [twist,if_pos (show (0 : ℤ)%2=0 from by decide)]
    exact LinearMap.congr_fun (nativeKellerMixedBarExteriorLeftInsertedD_extra21 F a b i.inner j r) x
  rw [h₁,h₂,hPair,map_neg]
  exact neg_add_cancel _

theorem nativeKellerMixedBarExteriorTotalLeftNewOutsideD_extra_zero21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
    let f := nativeKellerMixedBarExteriorTotalLeftD21 F a b (n-1) iH
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner i.leftDegree i.rightDegree
    nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n-1)+1=n from by omega)
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b f (s x))=0 := by
  intro iH f s
  have hz : f.linear (s x)=0 :=
    LinearMap.congr_fun
      (nativeKellerMixedBarExteriorLeftNewOutsideD_extra_zero21 F a b i.inner i.leftDegree i.rightDegree) x
  change nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n-1)+1=n from by omega)
    (nativeKellerMixedBarExteriorTotalPut21 F a b ((n-1)+1) f.target (f.linear (s x)))=0
  rw [hz,map_zero,map_zero]

#print axioms nativeKellerMixedBarExteriorTotalGradeCast_put_read21
#print axioms nativeKellerMixedBarExteriorTotalLeftInsertedUnary_mem21
#print axioms nativeKellerMixedBarExteriorTotalLeftInsertedUnary_extra21
#print axioms nativeKellerMixedBarExteriorTotalLeftNewOutsideD_extra_zero21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
