import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightInheritedPair21

/-! The inherited B-pair cancellation in the actual finite ordered
right roster. First read each real target in the same linear target
family, including the exact dependent shape transport. The complete
sum retains the newly introduced final pair list and no old pair. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private def nativeKellerExteriorInheritedPairCast21 {x y : T} {s t : NativeHochShape31 T x y} (e : s=t) :
    nativeHochTensor31 M s →ₗ[k] nativeHochTensor31 M t := by
  cases e
  exact LinearMap.id

private theorem nativeKellerExteriorInheritedPairCast_tag21 {x y : T} {s t : NativeHochShape31 T x y}
    (e : s=t) (q : nativeHochTensor31 M s) :
    (⟨s,q⟩ : Σ W : NativeHochShape31 T x y, (nativeHochTensor31 M W : Type (max u v))) =
      ⟨t,nativeKellerExteriorInheritedPairCast21 (M:=M) e q⟩ := by
  cases e
  rfl

def nativeKellerMixedBarExteriorRightPairRead21 {a₁ : S}
    (I : NativeGraphKellerIndex21 b a₁) (j : ℤ) (d : ℤ)
    {V : Type h} [AddCommGroup V] [Module k V]
    (read : ∀ K : NativeGraphKellerIndex21 b a₁, NativeKellerMixedBarExteriorCell21 F a b K j 0 →ₗ[k] V)
    (J : NativeKellerSidePairSite21 I.bSuffix) : NativeKellerMixedBarExteriorCell21 F a b I j 0 →ₗ[k] V :=
  let f := nativeKellerMixedInternalFaceFromB21 F I (nativeKellerSidePairFace21 M J d)
  (read f.target).comp (nativeKellerMixedBarExteriorCarryInside21 F a b I f j 0)

private theorem nativeKellerExteriorInheritedPairRead_ext21 {O A P B R V : Type*}
    [AddCommGroup O] [Module k O] [AddCommGroup A] [Module k A] [AddCommGroup P] [Module k P]
    [AddCommGroup B] [Module k B] [AddCommGroup R] [Module k R] [AddCommGroup V] [Module k V]
    (f g : (O ⊗[k] ((A ⊗[k] (P ⊗[k] B)) ⊗[k] R)) →ₗ[k] V)
    (h : ∀ o x z w e, f (o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] w)) ⊗ₜ[k] e)) =
      g (o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] w)) ⊗ₜ[k] e))) : f=g := by
  apply TensorProduct.ext'
  intro o q
  induction q using TensorProduct.induction_on with
  | zero => simp
  | tmul w e =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x zw =>
      induction zw using TensorProduct.induction_on with
      | zero => simp
      | tmul z w => exact h o x z w e
      | add z₀ z₁ ih₀ ih₁ => simp [TensorProduct.tmul_add,TensorProduct.add_tmul,ih₀,ih₁]
    | add w₀ w₁ ih₀ ih₁ => simp [TensorProduct.tmul_add,TensorProduct.add_tmul,ih₀,ih₁]
  | add q₀ q₁ ih₀ ih₁ => simp [TensorProduct.tmul_add,ih₀,ih₁]

theorem nativeKellerMixedBarExteriorRightInheritedPair_read21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (J : NativeKellerSidePairSite21 I.bSuffix) (j r : ℤ)
    {V : Type h} [AddCommGroup V] [Module k V]
    (read : ∀ K : NativeGraphKellerIndex21 b a₁, NativeKellerMixedBarExteriorCell21 F a b K j 0 →ₗ[k] V) :
    let I' := nativeKellerMixedAppendLastB21 I b r
    let d := j+(nativeHochDeg31 I.aPrefix+I.middleDegree)
    let old := nativeKellerMixedInternalFaceFromB21 F I (nativeKellerSidePairFace21 M J d)
    nativeKellerMixedBarExteriorRightPairRead21 F a b I' j d read (nativeKellerSidePairSiteAppendLast21 J b r) =
      (read (nativeKellerMixedAppendLastB21 old.target b r)).comp
        (nativeKellerMixedBarExteriorRightInheritedPair21 F a b I J j r) := by
  intro I' d old
  let U := nativeKellerSidePairSiteAppendLast21 J b r
  let new := nativeKellerSidePairFace21 M U d
  let f := nativeKellerMixedBarExteriorRightPairRead21 F a b I' j d read U
  let g := (read (nativeKellerMixedAppendLastB21 old.target b r)).comp
    (nativeKellerMixedBarExteriorRightInheritedPair21 F a b I J j r)
  change f=g
  apply nativeKellerExteriorInheritedPairRead_ext21
  intro o x z w e
  let Q := (Σ W : NativeHochShape31 T b I.cutB, (nativeHochTensor31 M W : Type (max u v)))
  let atShape (W : NativeHochShape31 T b I.cutB) : NativeGraphKellerIndex21 b a₁ :=
    ⟨I.cutA,I.cutB,I.aPrefix,I.middleDegree,W⟩
  let put (W : Q) : V := read (atShape W.1) (o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] W.2)) ⊗ₜ[k] e))
  let C := (nativeKellerSidePairFace21 M J d).target
  let C' := nativeHochShapeAppend31 C (.cons (z:=b₁) r (.nil b))
  let act := nativeKellerSidePairAppendLastLinear21 M J b r d
  let q := o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] w)) ⊗ₜ[k] e)
  have hcast : (⟨new.target,new.linear w⟩ : Q) = ⟨C',act w⟩ :=
    nativeKellerExteriorInheritedPairCast_tag21 (M:=M)
      (nativeKellerSidePairAppendLast_target21 M J b r d) (new.linear w)
  have hf : f q=put ⟨new.target,new.linear w⟩ := by
    change read (atShape new.target)
        (TensorProduct.map LinearMap.id (TensorProduct.map
          (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id new.linear)) LinearMap.id) q) =
      read (atShape new.target) (o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] new.linear w)) ⊗ₜ[k] e))
    simp only [q,TensorProduct.map_tmul,LinearMap.id_apply]
  have hg : g q=put ⟨C',act w⟩ := by
    change read (atShape C')
        (TensorProduct.map LinearMap.id (TensorProduct.map
          (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id act)) LinearMap.id) q) =
      read (atShape C') (o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] act w)) ⊗ₜ[k] e))
    simp only [q,TensorProduct.map_tmul,LinearMap.id_apply]
  exact hf.trans ((congrArg put hcast).trans hg.symm)

theorem nativeKellerMixedBarExteriorRightInheritedPairSum_cancel21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ)
    {V : Type h} [AddCommGroup V] [Module k V]
    (read : ∀ K : NativeGraphKellerIndex21 b a₁, NativeKellerMixedBarExteriorCell21 F a b K j 0 →ₗ[k] V)
    (x : NativeKellerMixedBarExteriorCell21 F a b I j r) :
    let I' := nativeKellerMixedAppendLastB21 I b r
    let d := j+(nativeHochDeg31 I.aPrefix+I.middleDegree)
    let sx := nativeKellerMixedBarExteriorRightExtra21 F a b I j r x
    let after := fun H : NativeKellerSidePairSite21 I'.bSuffix =>
      nativeKellerMixedBarExteriorRightPairRead21 F a b I' j d read H sx
    let before := fun J : NativeKellerSidePairSite21 I.bSuffix =>
      let old := nativeKellerMixedInternalFaceFromB21 F I (nativeKellerSidePairFace21 M J d)
      read (nativeKellerMixedAppendLastB21 old.target b r)
        (nativeKellerMixedBarExteriorRightExtra21 F a b old.target j r
          (nativeKellerMixedBarExteriorCarryInside21 F a b I old j r x))
    ((nativeKellerSidePairSites21 I'.bSuffix).map after).sum +
      ((nativeKellerSidePairSites21 I.bSuffix).map before).sum =
    ((nativeKellerSidePairAppendNew21 I.bSuffix b r).map after).sum := by
  intro I' d sx after before
  let step := fun J : NativeKellerSidePairSite21 I.bSuffix => nativeKellerSidePairSiteAppendLast21 J b r
  have hterm (J : NativeKellerSidePairSite21 I.bSuffix) : after (step J)=-before J := by
    let old := nativeKellerMixedInternalFaceFromB21 F I (nativeKellerSidePairFace21 M J d)
    let out := read (nativeKellerMixedAppendLastB21 old.target b r)
    have hr := LinearMap.congr_fun (nativeKellerMixedBarExteriorRightInheritedPair_read21 F a b I J j r read) sx
    have hc := LinearMap.congr_fun (nativeKellerMixedBarExteriorRightInheritedPair_extra21 F a b I J j r) x
    exact hr.trans ((congrArg out hc).trans (map_neg out _))
  have hsum : ∀ l : List (NativeKellerSidePairSite21 I.bSuffix),
      (l.map (after ∘ step)).sum=-(l.map before).sum := by
    intro l
    induction l with
    | nil => simp only [List.map_nil,List.sum_nil,neg_zero]
    | cons J l ih =>
      change after (step J)+(l.map (after ∘ step)).sum = -(before J+(l.map before).sum)
      calc
        _ = -before J + -(l.map before).sum := congrArg₂ (· + ·) (hterm J) ih
        _ = -(l.map before).sum + -before J := add_comm _ _
        _ = _ := (neg_add_rev (before J) (l.map before).sum).symm
  have hlist : nativeKellerSidePairSites21 I'.bSuffix =
      (nativeKellerSidePairSites21 I.bSuffix).map step ++ nativeKellerSidePairAppendNew21 I.bSuffix b r :=
    nativeKellerSidePairSites_appendLast21 I.bSuffix b r
  rw [hlist,List.map_append,List.sum_append,List.map_map,hsum]
  let u := ((nativeKellerSidePairSites21 I.bSuffix).map before).sum
  let v := ((nativeKellerSidePairAppendNew21 I.bSuffix b r).map after).sum
  change (-u+v)+u=v
  calc
    _ = (-u+u)+v := by ac_rfl
    _ = _ := by rw [neg_add_cancel,zero_add]

#print axioms nativeKellerMixedBarExteriorRightPairRead21
#print axioms nativeKellerMixedBarExteriorRightInheritedPair_read21
#print axioms nativeKellerMixedBarExteriorRightInheritedPairSum_cancel21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
