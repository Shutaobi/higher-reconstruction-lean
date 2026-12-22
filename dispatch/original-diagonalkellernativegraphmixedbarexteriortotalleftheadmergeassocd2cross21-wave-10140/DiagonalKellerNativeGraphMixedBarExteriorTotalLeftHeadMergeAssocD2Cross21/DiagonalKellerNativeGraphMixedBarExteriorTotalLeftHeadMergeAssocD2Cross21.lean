import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! The two actual left exterior products on a two-head A prefix
cancel the first interior A merge followed by that exterior
product. This is associativity at the original suspended head,
with the two exterior degrees transported into one total cell. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalLeftPair_phaseRead21 {X Y Z V : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup V] [Module k V]
    (s t τ : ℤ) (e : (s+t)%2=τ%2)
    (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z) (read : Z →ₗ[k] V) (x : X) :
    read ((twist s g) ((twist t f) x))=twist τ (read (g (f x))) := by
  by_cases hs : s%2=0
  · by_cases ht : t%2=0
    · have h : τ%2=0 := by omega
      simp only [twist,if_pos hs,if_pos ht,if_pos h]
    · have h : τ%2≠0 := by omega
      simp only [twist,if_pos hs,if_neg ht,if_neg h,LinearMap.neg_apply,map_neg]
  · by_cases ht : t%2=0
    · have h : τ%2≠0 := by omega
      simp only [twist,if_neg hs,if_pos ht,if_neg h,LinearMap.neg_apply,map_neg]
    · have h : τ%2=0 := by omega
      simp only [twist,if_neg hs,if_neg ht,if_pos h,LinearMap.neg_apply,map_neg,neg_neg]

private theorem totalLeftPair_valueTwist21 {X V : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup V] [Module k V]
    (s : ℤ) (f : X →ₗ[k] V) (x : X) : f (twist s x)=twist s (f x) := by
  by_cases h : s%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,map_neg]

private theorem totalLeftPair_cancelSigns21 {V : Type*} [AddCommGroup V]
    (p : ℤ) (x : V) : twist p x+twist (p-1) x=0 := by
  have h : twist ((p-1)+1) x= -(twist (p-1) x) := by rw [twist_succ]
  have e : p=(p-1)+1 := by omega
  exact (congrArg (fun v => v+twist (p-1) x)
    ((congrArg (fun d : ℤ => twist d x) e).trans h)).trans (neg_add_cancel _)

private theorem totalLeftPair_readProduct21 {b₀ : T} {a₁ a₂ : S}
    (Q : ℤ) (I : NativeGraphKellerIndex21 b₀ a₁) (r : ℤ) {j p s : ℤ}
    (e : j+p=s) (o : (L.hom a₂ a).X j) (g : (L.hom a₁ a₂).X p)
    (tail : NativeGraphKellerCellInput21 F I ⊗[k] (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorTotalRead21 F a b Q I (j+p) r
        (L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o g ⊗ₜ[k] tail) =
      nativeKellerMixedBarExteriorTotalRead21 F a b Q I s r
        (L.m (a:=a₁) (b:=a₂) (c:=a) e o g ⊗ₜ[k] tail) := by
  cases e
  rfl

private theorem totalLeftPair_mergeCarry_pure21 {b₀ : T} {a₁ a₂ a₃ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p q r : ℤ)
    (o : (L.hom a₃ a).X j) (g : (L.hom a₂ a₃).X p) (h : (L.hom a₁ a₂).X q)
    (v : nativeHochTuple31 L I.aPrefix) (Z : NativeKellerMixedBarMiddleRight21 F I) (y : (M.hom b b₀).X r) :
    let K := nativeGraphKellerIndexPrepend21 a₃ p (nativeGraphKellerIndexPrepend21 a₂ q I)
    let A₀ := nativeKellerBarSideMergeHead21 L (a₁:=a₂) (a₂:=a₃) I.aPrefix 0 p q
    let W := nativeKellerMixedInternalFaceFromA21 F K A₀
    let X := nativeHochPureTensor31 (L:=L) I.aPrefix v
    let ν := L.m (a:=a₁) (b:=a₂) (c:=a₃) (rfl : p+q=p+q) g h
    nativeKellerMixedBarExteriorCarryInside21 F a b K W j r
      (o ⊗ₜ[k] (((g ⊗ₜ[k] (h ⊗ₜ[k] X)) ⊗ₜ[k] Z) ⊗ₜ[k] y)) =
      o ⊗ₜ[k] (((twist (p-1) ν ⊗ₜ[k] X) ⊗ₜ[k] Z) ⊗ₜ[k] y) := by
  intro K A₀ W X ν
  let idP : NativeKellerMixedBarMiddleRight21 F I →ₗ[k] NativeKellerMixedBarMiddleRight21 F I := LinearMap.id
  let idR : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r := LinearMap.id
  have hA : A₀.linear (g ⊗ₜ[k] (h ⊗ₜ[k] X))=twist (p-1) ν ⊗ₜ[k] X := by
    simpa only [zero_add] using nativeKellerBarSideMergeHead_pure21 L I.aPrefix 0 g h v
  have hRaw : nativeKellerMixedBarExteriorCarryInside21 F a b K W j r
      (o ⊗ₜ[k] (((g ⊗ₜ[k] (h ⊗ₜ[k] X)) ⊗ₜ[k] Z) ⊗ₜ[k] y)) =
      o ⊗ₜ[k] (((A₀.linear (g ⊗ₜ[k] (h ⊗ₜ[k] X))) ⊗ₜ[k] Z) ⊗ₜ[k] y) :=
    nativeKellerMixedBarExteriorTailMap_pure21 F a b K W.target j A₀.linear idP idR o
      (g ⊗ₜ[k] (h ⊗ₜ[k] X)) Z y
  exact hRaw.trans (congrArg (fun X' => o ⊗ₜ[k] ((X' ⊗ₜ[k] Z) ⊗ₜ[k] y)) hA)

private theorem totalLeftPair_ooPure_read21 {b₀ : T} {a₁ a₂ a₃ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (Q j p q r : ℤ)
    (o : (L.hom a₃ a).X j) (g : (L.hom a₂ a₃).X p) (h : (L.hom a₁ a₂).X q)
    (A : nativeHochTensor31 L I.aPrefix) (Z : NativeKellerMixedBarMiddleRight21 F I) (y : (M.hom b b₀).X r) :
    let J := nativeGraphKellerIndexPrepend21 a₂ q I
    let f := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₃) J r (rfl : j+p=j+p)
    let gO := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : (j+p)+q=(j+p)+q)
    let read := nativeKellerMixedBarExteriorTotalRead21 F a b Q I ((j+p)+q) r
    let μ := L.m (a:=a₂) (b:=a₃) (c:=a) (rfl : j+p=j+p) o g
    let ξ := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : (j+p)+q=(j+p)+q) μ h
    let x := o ⊗ₜ[k] (((g ⊗ₜ[k] (h ⊗ₜ[k] A)) ⊗ₜ[k] Z) ⊗ₜ[k] y)
    read ((twist (j+p) gO) ((twist j f) x))=twist p (read (ξ ⊗ₜ[k] ((A ⊗ₜ[k] Z) ⊗ₜ[k] y))) := by
  intro J f gO read μ ξ x
  have hp : ((j+p)+j)%2=p%2 := by omega
  have hraw : gO (f x)=ξ ⊗ₜ[k] ((A ⊗ₜ[k] Z) ⊗ₜ[k] y) :=
    (congrArg gO (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₃)
      J r (rfl : j+p=j+p) o g (h ⊗ₜ[k] A) Z y)).trans
      (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂)
        I r (rfl : (j+p)+q=(j+p)+q) μ h A Z y)
  exact (totalLeftPair_phaseRead21 (j+p) j p hp f gO read x).trans
    (congrArg (fun t => twist p (read t)) hraw)

private theorem totalLeftPair_moPure_read21 {b₀ : T} {a₁ a₂ a₃ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (Q j p q r : ℤ)
    (o : (L.hom a₃ a).X j) (g : (L.hom a₂ a₃).X p) (h : (L.hom a₁ a₂).X q)
    (v : nativeHochTuple31 L I.aPrefix) (Z : NativeKellerMixedBarMiddleRight21 F I) (y : (M.hom b b₀).X r) :
    let K := nativeGraphKellerIndexPrepend21 a₃ p (nativeGraphKellerIndexPrepend21 a₂ q I)
    let A₀ := nativeKellerBarSideMergeHead21 L (a₁:=a₂) (a₂:=a₃) I.aPrefix 0 p q
    let u₀ := nativeKellerMixedBarExteriorCarryInside21 F a b K (nativeKellerMixedInternalFaceFromA21 F K A₀) j r
    let gM := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₃) I r (rfl : j+(p+q)=j+(p+q))
    let read := nativeKellerMixedBarExteriorTotalRead21 F a b Q I ((j+p)+q) r
    let read' := nativeKellerMixedBarExteriorTotalRead21 F a b Q I (j+(p+q)) r
    let ν := L.m (a:=a₁) (b:=a₂) (c:=a₃) (rfl : p+q=p+q) g h
    let η := L.m (a:=a₁) (b:=a₃) (c:=a) (add_assoc j p q).symm o ν
    let A := nativeHochPureTensor31 (L:=L) I.aPrefix v
    let tail := (A ⊗ₜ[k] Z) ⊗ₜ[k] y
    let x := o ⊗ₜ[k] (((g ⊗ₜ[k] (h ⊗ₜ[k] A)) ⊗ₜ[k] Z) ⊗ₜ[k] y)
    read' ((twist j gM) ((twist j u₀) x))=twist (p-1) (read (η ⊗ₜ[k] tail)) := by
  intro K A₀ u₀ gM read read' ν η A tail x
  let e' : j+(p+q)=(j+p)+q := (add_assoc j p q).symm
  let m := L.m (a:=a₁) (b:=a₃) (c:=a) e' o
  let enter := (TensorProduct.mk k ((L.hom a₁ a).X ((j+p)+q))
    (NativeGraphKellerCellInput21 F I ⊗[k] (M.hom b b₀).X r)).flip tail
  let readCoeff := (read.comp enter).comp m
  have he : (j+j)%2=(0:ℤ)%2 := by omega
  have hM : u₀ x=o ⊗ₜ[k] (((twist (p-1) ν ⊗ₜ[k] A) ⊗ₜ[k] Z) ⊗ₜ[k] y) :=
    totalLeftPair_mergeCarry_pure21 F a b I j p q r o g h v Z y
  have hraw : gM (u₀ x)=
      L.m (a:=a₁) (b:=a₃) (c:=a) (rfl : j+(p+q)=j+(p+q)) o (twist (p-1) ν) ⊗ₜ[k] tail :=
    (congrArg gM hM).trans (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₃)
      I r (rfl : j+(p+q)=j+(p+q)) o (twist (p-1) ν) A Z y)
  calc
    _ = read' (gM (u₀ x)) := (totalLeftPair_phaseRead21 j j 0 he u₀ gM read' x).trans
      (by simp only [twist,if_pos (show (0 : ℤ)%2=0 by decide)])
    _ = read' (L.m (a:=a₁) (b:=a₃) (c:=a) (rfl : j+(p+q)=j+(p+q)) o
        (twist (p-1) ν) ⊗ₜ[k] tail) := congrArg read' hraw
    _ = readCoeff (twist (p-1) ν) := totalLeftPair_readProduct21 F a b Q I r e' o (twist (p-1) ν) tail
    _ = _ := totalLeftPair_valueTwist21 (p-1) readCoeff ν

theorem nativeKellerMixedBarExteriorTotalLeftHeadMergeAssoc_cross21
    {n : ℤ} {b₀ : T} {a₁ a₂ a₃ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p q r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (nativeGraphKellerIndexPrepend21 a₃ p (nativeGraphKellerIndexPrepend21 a₂ q I)) j r=n) :
    let J := nativeGraphKellerIndexPrepend21 a₂ q I
    let K := nativeGraphKellerIndexPrepend21 a₃ p J
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₃,K,j,r,e⟩
    let A₀ := nativeKellerBarSideMergeHead21 L (a₁:=a₂) (a₂:=a₃) I.aPrefix 0 p q
    let W := nativeKellerMixedInternalFaceFromA21 F K A₀
    let fM := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i W
    let fO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₃) J j p r e
    let fOO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I (j+p) q r fO.target.total
    let fMO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₃) I j (p+q) r fM.target.total
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fOO).comp fO.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fMO).comp fM.linear=0 := by
  intro J K i A₀ W fM fO fOO fMO
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o aT z bT y x
  rcases aT with ⟨g,h,v⟩
  let A := nativeHochPureTensor31 (L:=L) I.aPrefix v
  let Z : NativeKellerMixedBarMiddleRight21 F I :=
    z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix bT
  let tail : NativeGraphKellerCellInput21 F I ⊗[k] (M.hom b b₀).X r := (A ⊗ₜ[k] Z) ⊗ₜ[k] y
  let Q := (n+1)+1
  let ρ := nativeKellerMixedBarExteriorTotalRead21 F a b Q I ((j+p)+q) r
  let μ := L.m (a:=a₂) (b:=a₃) (c:=a) (rfl : j+p=j+p) o g
  let ν := L.m (a:=a₁) (b:=a₂) (c:=a₃) (rfl : p+q=p+q) g h
  let ξ := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : (j+p)+q=(j+p)+q) μ h
  let η := L.m (a:=a₁) (b:=a₃) (c:=a) (add_assoc j p q).symm o ν
  have hAssoc : ξ=η :=
    Table.Graph.assoc F (A:=Sum.inl a₁) (B:=Sum.inl a₂) (C:=Sum.inl a₃) (D:=Sum.inl a)
      (rfl : j+p=j+p) (rfl : (j+p)+q=(j+p)+q) o g h
  let z₀ := ρ (ξ ⊗ₜ[k] tail)
  have hOO : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fOO (fO.linear x)=twist p z₀ :=
    (LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalRead_ofDegree21 F a b Q I ((j+p)+q) r
      fOO.target.total).symm (fOO.linear (fO.linear x))).trans
        (totalLeftPair_ooPure_read21 F a b I Q j p q r o g h A Z y)
  have hMO : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fMO (fM.linear x)=twist (p-1) z₀ :=
    (LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalRead_ofDegree21 F a b Q I (j+(p+q)) r
      fMO.target.total).symm (fMO.linear (fM.linear x))).trans
        ((totalLeftPair_moPure_read21 F a b I Q j p q r o g h v Z y).trans
          (congrArg (fun t => twist (p-1) (ρ (t ⊗ₜ[k] tail))) hAssoc.symm))
  change nativeKellerMixedBarExteriorTotalFaceRead21 F a b fOO (fO.linear x)+
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b fMO (fM.linear x)=0
  exact (congrArg₂ (fun z w => z+w) hOO hMO).trans (totalLeftPair_cancelSigns21 p z₀)

#print axioms nativeKellerMixedBarExteriorTotalLeftHeadMergeAssoc_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
