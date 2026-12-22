import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftSeam21

/-! The left exterior product and the actual unary on the unique
unsuspended P_F slot. The two native paths leave the same A/B
tail and both apply the original M differential to P_F.
Removing the first A head changes the P_F phase by one, even
when that head is the only A letter. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalLeftMiddle_applyTwist21 {X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (d : ℤ) (f : X →ₗ[k] Y) (x : X) : (twist d f) x=twist d (f x) := by
  by_cases h : d%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply]

private theorem totalLeftMiddle_rawPure21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j r : ℤ)
    (o : (L.hom a₁ a).X j) (A : nativeHochTensor31 L I.aPrefix)
    (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (B : nativeHochTensor31 M I.bSuffix) (y : (M.hom b b₀).X r) :
    let U := nativeKellerMixedInternalFaceMiddleD21 F I
    let raw := nativeKellerMixedBarExteriorCarryInside21 F a b I U j r
    let dz := (M.hom I.cutB (F.obj I.cutA)).d I.middleDegree z
    raw (o ⊗ₜ[k] ((A ⊗ₜ[k] (z ⊗ₜ[k] B)) ⊗ₜ[k] y)) =
      o ⊗ₜ[k] ((A ⊗ₜ[k] (twist (nativeHochDeg31 I.aPrefix) dz ⊗ₜ[k] B)) ⊗ₜ[k] y) := by
  intro U raw dz
  let X : NativeGraphKellerCellInput21 F I := A ⊗ₜ[k] (z ⊗ₜ[k] B)
  let idO : (L.hom a₁ a).X j →ₗ[k] (L.hom a₁ a).X j := LinearMap.id
  let idR : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r := LinearMap.id
  let T := TensorProduct.map U.linear idR
  have hU : U.linear X=A ⊗ₜ[k] (twist (nativeHochDeg31 I.aPrefix) dz ⊗ₜ[k] B) :=
    nativeKellerMixedMiddleTensorD_pure21 F I.aPrefix I.bSuffix A z B
  have hRaw : raw (o ⊗ₜ[k] (X ⊗ₜ[k] y))=o ⊗ₜ[k] (U.linear X ⊗ₜ[k] y) :=
    (TensorProduct.map_tmul idO T o (X ⊗ₜ[k] y)).trans
      (congrArg (fun x => o ⊗ₜ[k] x) (TensorProduct.map_tmul U.linear idR X y))
  exact hRaw.trans (congrArg (fun x => o ⊗ₜ[k] (x ⊗ₜ[k] y)) hU)

private theorem totalLeftMiddle_signedOuterPure21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (o : (L.hom a₂ a).X j) (h : (L.hom a₁ a₂).X p)
    (A : nativeHochTensor31 L I.aPrefix) (Z : NativeKellerMixedBarMiddleRight21 F I)
    (y : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
      (o ⊗ₜ[k] (((h ⊗ₜ[k] A) ⊗ₜ[k] Z) ⊗ₜ[k] y)) =
      twist j (L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o h) ⊗ₜ[k]
        ((A ⊗ₜ[k] Z) ⊗ₜ[k] y) := by
  let f := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
  let x := o ⊗ₜ[k] (((h ⊗ₜ[k] A) ⊗ₜ[k] Z) ⊗ₜ[k] y)
  let μ := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o h
  let pack := (TensorProduct.mk k ((L.hom a₁ a).X (j+p))
    (NativeGraphKellerCellInput21 F I ⊗[k] (M.hom b b₀).X r)).flip ((A ⊗ₜ[k] Z) ⊗ₜ[k] y)
  change (twist j f) x=pack (twist j μ)
  exact (totalLeftMiddle_applyTwist21 j f x).trans
    ((congrArg (twist j) (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂)
      I r (rfl : j+p=j+p) o h A Z y)).trans (twist_map pack j μ).symm)

private theorem totalLeftMiddle_signedPure21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j r : ℤ)
    (o : (L.hom a₁ a).X j) (A : nativeHochTensor31 L I.aPrefix)
    (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree)
    (B : nativeHochTensor31 M I.bSuffix) (y : (M.hom b b₀).X r) :
    let U := nativeKellerMixedInternalFaceMiddleD21 F I
    let raw := nativeKellerMixedBarExteriorCarryInside21 F a b I U j r
    let pack := nativeKellerMixedBarExteriorMiddleAt21 F a b U.target j r o A B y
    let dz := (M.hom I.cutB (F.obj I.cutA)).d I.middleDegree z
    (twist j raw) (o ⊗ₜ[k] ((A ⊗ₜ[k] (z ⊗ₜ[k] B)) ⊗ₜ[k] y)) =
      pack (twist (j+nativeHochDeg31 I.aPrefix) dz) := by
  intro U raw pack dz
  let x := o ⊗ₜ[k] ((A ⊗ₜ[k] (z ⊗ₜ[k] B)) ⊗ₜ[k] y)
  let α := nativeHochDeg31 I.aPrefix
  have hraw : raw x=pack (twist α dz) := totalLeftMiddle_rawPure21 F a b I j r o A z B y
  calc
    _ = twist j (raw x) := totalLeftMiddle_applyTwist21 j raw x
    _ = twist j (pack (twist α dz)) := congrArg (twist j) hraw
    _ = pack (twist j (twist α dz)) := (twist_map pack j (twist α dz)).symm
    _ = _ := congrArg pack (DiagonalRight.twist_sum j α dz).symm

theorem nativeKellerMixedBarExteriorTotalLeftOuterMiddleD_cross21 {n : ℤ} {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (nativeGraphKellerIndexPrepend21 a₂ p I) j r=n) :
    let K := nativeGraphKellerIndexPrepend21 a₂ p I
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,K,j,r,e⟩
    let U := nativeKellerMixedInternalFaceMiddleD21 F I
    let V := nativeKellerMixedInternalFaceMiddleD21 F K
    let fO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j p r e
    let fM := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i V
    let fOM := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fO.target U
    let fMO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) U.target j p r fM.target.total
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fOM).comp fO.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fMO).comp fM.linear=0 := by
  intro K i U V fO fM fOM fMO
  let d₀ := twist (j+p) (nativeKellerMixedBarExteriorCarryInside21 F a b I U (j+p) r)
  let d₁ := twist j (nativeKellerMixedBarExteriorCarryInside21 F a b K V j r)
  let g₀ := nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
  let g₁ := nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a₂) U.target r (rfl : j+p=j+p)
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o aT z bT y x
  rcases aT with ⟨h,v⟩
  let A := nativeHochPureTensor31 (L:=L) I.aPrefix v
  let B := nativeHochPureTensor31 (L:=M) I.bSuffix bT
  let μ := twist j (L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o h)
  let dz := (M.hom I.cutB (F.obj I.cutA)).d I.middleDegree z
  let pack := nativeKellerMixedBarExteriorMiddleAt21 F a b U.target (j+p) r μ A B y
  let β := (j+p)+nativeHochDeg31 I.aPrefix
  let α := j+nativeHochDeg31 K.aPrefix
  have hOM : d₀ (g₀ x)=pack (twist β dz) :=
    (congrArg d₀ (totalLeftMiddle_signedOuterPure21 F a b (a₂:=a₂) I j p r o h A (z ⊗ₜ[k] B) y)).trans
      (totalLeftMiddle_signedPure21 F a b I (j+p) r μ A z B y)
  have hMO : g₁ (d₁ x)=pack (twist α dz) :=
    (congrArg g₁ (totalLeftMiddle_signedPure21 F a b K j r o (h ⊗ₜ[k] A) z B y)).trans
      (totalLeftMiddle_signedOuterPure21 F a b (a₂:=a₂) U.target j p r o h A (twist α dz ⊗ₜ[k] B) y)
  have ePhase : β=α+1 := by
    change (j+p)+nativeHochDeg31 I.aPrefix=(j+(p-1+nativeHochDeg31 I.aPrefix))+1
    omega
  have hPhase : twist β dz= -(twist α dz) := by
    calc
      _ = twist (α+1) dz := congrArg (fun i : ℤ => twist i dz) ePhase
      _ = _ := by rw [twist_succ]
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b ((n+1)+1) fMO.target
  let read := put.comp pack
  change put (d₀ (g₀ x))+put (g₁ (d₁ x))=0
  calc
    _ = read (twist β dz)+read (twist α dz) :=
      congrArg₂ (fun z w => z+w) (congrArg put hOM) (congrArg put hMO)
    _ = read (-(twist α dz))+read (twist α dz) := congrArg (fun z => read z+read (twist α dz)) hPhase
    _ = -(read (twist α dz))+read (twist α dz) :=
      congrArg (fun z => z+read (twist α dz)) (map_neg read (twist α dz))
    _ = _ := neg_add_cancel _

#print axioms nativeKellerMixedBarExteriorTotalLeftOuterMiddleD_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
