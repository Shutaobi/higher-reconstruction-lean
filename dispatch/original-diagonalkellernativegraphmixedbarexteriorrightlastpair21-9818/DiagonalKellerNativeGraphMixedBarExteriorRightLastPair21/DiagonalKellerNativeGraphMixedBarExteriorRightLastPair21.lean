import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightOuter21

/-! Multiplication at the actual last two B slots on the recursively
appended original word. The two established LastBSplits remove
exactly those slots, in order, and the established inverse split
inserts their product. No other inside factors move. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedRightLastPairInside21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (p r : ℤ) :
    NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 (nativeKellerMixedAppendLastB21 I b₀ p) b r) →ₗ[k]
      NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 I b (p+r)) :=
  let C := NativeGraphKellerCellInput21 F I
  let P := (M.hom b₀ b₁).X p
  let R := (M.hom b b₀).X r
  let E₀ := nativeKellerMixedLastBSplit21 F I b₀ p
  let E₁ := nativeKellerMixedLastBSplit21 F (nativeKellerMixedAppendLastB21 I b₀ p) b r
  let E₂ := nativeKellerMixedLastBSplit21 F I b (p+r)
  let μ := TensorProduct.lift (M.m (a:=b) (b:=b₀) (c:=b₁) (rfl : p+r=p+r))
  E₂.symm.toLinearMap.comp ((TensorProduct.map (LinearMap.id : C →ₗ[k] C) μ).comp
    ((TensorProduct.assoc k C P R).toLinearMap.comp
      ((TensorProduct.map E₀.toLinearMap (LinearMap.id : R →ₗ[k] R)).comp E₁.toLinearMap)))

theorem nativeKellerMixedRightLastPairInside_split21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) {p r : ℤ}
    (x : NativeGraphKellerCellInput21 F I) (y : (M.hom b₀ b₁).X p) (e : (M.hom b b₀).X r) :
    let E₀ := nativeKellerMixedLastBSplit21 F I b₀ p
    let E₁ := nativeKellerMixedLastBSplit21 F (nativeKellerMixedAppendLastB21 I b₀ p) b r
    let E₂ := nativeKellerMixedLastBSplit21 F I b (p+r)
    nativeKellerMixedRightLastPairInside21 F b I b₀ p r (E₁.symm ((E₀.symm (x ⊗ₜ[k] y)) ⊗ₜ[k] e)) =
      E₂.symm (x ⊗ₜ[k] M.m (a:=b) (b:=b₀) (c:=b₁) (rfl : p+r=p+r) y e) := by
  intro E₀ E₁ E₂
  let C := NativeGraphKellerCellInput21 F I
  let P := (M.hom b₀ b₁).X p
  let R := (M.hom b b₀).X r
  let idC : C →ₗ[k] C := LinearMap.id
  let idR : R →ₗ[k] R := LinearMap.id
  let E := TensorProduct.assoc k C P R
  let q := E₀.symm (x ⊗ₜ[k] y)
  let z := M.m (a:=b) (b:=b₀) (c:=b₁) (rfl : p+r=p+r) y e
  let μ := TensorProduct.lift (M.m (a:=b) (b:=b₀) (c:=b₁) (rfl : p+r=p+r))
  let before := TensorProduct.map E₀.toLinearMap idR
  let finish := TensorProduct.map idC μ
  let core := finish.comp (E.toLinearMap.comp before)
  have hb : before (q ⊗ₜ[k] e)=(x ⊗ₜ[k] y) ⊗ₜ[k] e :=
    (TensorProduct.map_tmul E₀.toLinearMap idR q e).trans
      (congrArg (fun t => t ⊗ₜ[k] e) (E₀.apply_symm_apply _))
  have hμ : μ (y ⊗ₜ[k] e)=z := TensorProduct.lift.tmul y e
  have hc : core (q ⊗ₜ[k] e)=x ⊗ₜ[k] z := by
    change finish (E (before (q ⊗ₜ[k] e)))=_
    calc
      _ = finish (E ((x ⊗ₜ[k] y) ⊗ₜ[k] e)) := congrArg (fun t => finish (E t)) hb
      _ = finish (x ⊗ₜ[k] (y ⊗ₜ[k] e)) := congrArg finish (TensorProduct.assoc_tmul x y e)
      _ = x ⊗ₜ[k] μ (y ⊗ₜ[k] e) := TensorProduct.map_tmul idC μ x (y ⊗ₜ[k] e)
      _ = _ := congrArg (fun t => x ⊗ₜ[k] t) hμ
  change E₂.symm (core (E₁ (E₁.symm (q ⊗ₜ[k] e))))=E₂.symm (x ⊗ₜ[k] z)
  exact congrArg E₂.symm ((congrArg core (E₁.apply_symm_apply _)).trans hc)

def nativeKellerMixedBarExteriorRightRawLastPair21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 (nativeKellerMixedAppendLastB21 I b₀ p) b r) j 0 →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b (p+r)) j 0 :=
  let O := (L.hom a₁ a).X j
  let R := (M.hom b b).X 0
  TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (TensorProduct.map (nativeKellerMixedRightLastPairInside21 F b I b₀ p r) (LinearMap.id : R →ₗ[k] R))

theorem nativeKellerMixedBarExteriorRightRawLastPair_split21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j : ℤ) {p r : ℤ}
    (o : (L.hom a₁ a).X j) (x : NativeGraphKellerCellInput21 F I)
    (y : (M.hom b₀ b₁).X p) (e : (M.hom b b₀).X r) (t : (M.hom b b).X 0) :
    let E₀ := nativeKellerMixedLastBSplit21 F I b₀ p
    let E₁ := nativeKellerMixedLastBSplit21 F (nativeKellerMixedAppendLastB21 I b₀ p) b r
    let E₂ := nativeKellerMixedLastBSplit21 F I b (p+r)
    nativeKellerMixedBarExteriorRightRawLastPair21 F a b I b₀ j p r
      (o ⊗ₜ[k] ((E₁.symm ((E₀.symm (x ⊗ₜ[k] y)) ⊗ₜ[k] e)) ⊗ₜ[k] t)) =
      o ⊗ₜ[k] ((E₂.symm (x ⊗ₜ[k] M.m (a:=b) (b:=b₀) (c:=b₁) (rfl : p+r=p+r) y e)) ⊗ₜ[k] t) := by
  intro E₀ E₁ E₂
  let f := nativeKellerMixedRightLastPairInside21 F b I b₀ p r
  let q := E₁.symm ((E₀.symm (x ⊗ₜ[k] y)) ⊗ₜ[k] e)
  let idO : (L.hom a₁ a).X j →ₗ[k] (L.hom a₁ a).X j := LinearMap.id
  let idR : (M.hom b b).X 0 →ₗ[k] (M.hom b b).X 0 := LinearMap.id
  exact (TensorProduct.map_tmul idO (TensorProduct.map f idR) o (q ⊗ₜ[k] t)).trans
    (congrArg (fun z => o ⊗ₜ[k] z)
      ((TensorProduct.map_tmul f idR q t).trans
        (congrArg (fun z => z ⊗ₜ[k] t) (nativeKellerMixedRightLastPairInside_split21 F b I b₀ x y e))))

def nativeKellerMixedBarExteriorRightSignedLastPair21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 (nativeKellerMixedAppendLastB21 I b₀ p) b r) j 0 →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b (p+r)) j 0 :=
  twist (j+nativeGraphKellerCellOutDegree21 (nativeKellerMixedAppendLastB21 I b₀ p) 0)
    (nativeKellerMixedBarExteriorRightRawLastPair21 F a b I b₀ j p r)

theorem nativeKellerMixedBarExteriorRightLastPair_phase21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p : ℤ) :
    j+nativeGraphKellerCellOutDegree21 (nativeKellerMixedAppendLastB21 I b₀ p) 0 =
      (j+(nativeHochDeg31 I.aPrefix+I.middleDegree))+nativeHochDeg31 I.bSuffix+(p-1) := by
  have he : nativeHochDeg31 (nativeKellerMixedAppendLastB21 I b₀ p).bSuffix =
      nativeHochDeg31 I.bSuffix+(p-1) := by
    calc
      _ = nativeHochDeg31 I.bSuffix + nativeHochDeg31 (.cons (z:=b₁) p (.nil b₀)) :=
        nativeHochShapeAppend_deg31 I.bSuffix (.cons (z:=b₁) p (.nil b₀))
      _ = _ := by
        change nativeHochDeg31 I.bSuffix+(p-1+0)=nativeHochDeg31 I.bSuffix+(p-1)
        omega
  change j+((nativeHochDeg31 I.aPrefix+(I.middleDegree+
    nativeHochDeg31 (nativeKellerMixedAppendLastB21 I b₀ p).bSuffix))+0) =
    (j+(nativeHochDeg31 I.aPrefix+I.middleDegree))+nativeHochDeg31 I.bSuffix+(p-1)
  rw [he]
  omega

#print axioms nativeKellerMixedRightLastPairInside21
#print axioms nativeKellerMixedRightLastPairInside_split21
#print axioms nativeKellerMixedBarExteriorRightRawLastPair21
#print axioms nativeKellerMixedBarExteriorRightRawLastPair_split21
#print axioms nativeKellerMixedBarExteriorRightSignedLastPair21
#print axioms nativeKellerMixedBarExteriorRightLastPair_phase21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
