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

private theorem totalLeftMiddle_phaseRead21 {X Y Z V : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup V] [Module k V]
    (d e p : ℤ) (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z) (pack : V →ₗ[k] Z) (x : X) (z : V)
    (h : g (f x)=pack (twist p z)) :
    (twist d g) ((twist e f) x)=twist (d+(e+p)) (pack z) := by
  calc
    _ = twist d (g ((twist e f) x)) := totalLeftMiddle_applyTwist21 d g ((twist e f) x)
    _ = twist d (g (twist e (f x))) :=
      congrArg (fun y => twist d (g y)) (totalLeftMiddle_applyTwist21 e f x)
    _ = twist d (twist e (g (f x))) := congrArg (twist d) (twist_map g e (f x))
    _ = twist d (twist e (pack (twist p z))) := congrArg (fun y => twist d (twist e y)) h
    _ = twist d (twist e (twist p (pack z))) := congrArg (fun y => twist d (twist e y)) (twist_map pack p z)
    _ = twist d (twist (e+p) (pack z)) := congrArg (twist d) (DiagonalRight.twist_sum e p (pack z)).symm
    _ = _ := (DiagonalRight.twist_sum d (e+p) (pack z)).symm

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
  let d₀ := nativeKellerMixedBarExteriorCarryInside21 F a b I U (j+p) r
  let d₁ := nativeKellerMixedBarExteriorCarryInside21 F a b K V j r
  let g₀ := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
  let g₁ := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) U.target r (rfl : j+p=j+p)
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o aT z bT y x
  rcases aT with ⟨h,v⟩
  let A := nativeHochPureTensor31 (L:=L) I.aPrefix v
  let B := nativeHochPureTensor31 (L:=M) I.bSuffix bT
  let μ := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o h
  let dz := (M.hom I.cutB (F.obj I.cutA)).d I.middleDegree z
  let pack := nativeKellerMixedBarExteriorMiddleAt21 F a b U.target (j+p) r μ A B y
  let γ := nativeHochDeg31 I.aPrefix
  let γ' := nativeHochDeg31 K.aPrefix
  have hOM₀ : d₀ (g₀ x)=pack (twist γ dz) :=
    (congrArg d₀ (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂)
      I r (rfl : j+p=j+p) o h A (z ⊗ₜ[k] B) y)).trans
      (totalLeftMiddle_rawPure21 F a b I (j+p) r μ A z B y)
  have hMO₀ : g₁ (d₁ x)=pack (twist γ' dz) :=
    (congrArg g₁ (totalLeftMiddle_rawPure21 F a b K j r o (h ⊗ₜ[k] A) z B y)).trans
      (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂) U.target r
        (rfl : j+p=j+p) o h A (twist γ' dz ⊗ₜ[k] B) y)
  let β := (j+p)+(j+γ)
  let α := j+(j+γ')
  let w := pack dz
  have hOM : fOM.linear (fO.linear x)=twist β w :=
    totalLeftMiddle_phaseRead21 (j+p) j γ g₀ d₀ pack x dz hOM₀
  have hMO : fMO.linear (fM.linear x)=twist α w :=
    totalLeftMiddle_phaseRead21 j j γ' d₁ g₁ pack x dz hMO₀
  have hPhase : β=α+1 := by
    change (j+p)+(j+nativeHochDeg31 I.aPrefix)=(j+(j+(p-1+nativeHochDeg31 I.aPrefix)))+1
    omega
  have hOpp : fOM.linear (fO.linear x)= -(fMO.linear (fM.linear x)) := by
    calc
      _ = twist β w := hOM
      _ = twist (α+1) w := congrArg (fun i : ℤ => twist i w) hPhase
      _ = -(twist α w) := by rw [twist_succ]
      _ = _ := congrArg Neg.neg hMO.symm
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b ((n+1)+1) fMO.target
  let z₀ := fMO.linear (fM.linear x)
  change put (fOM.linear (fO.linear x))+put z₀=0
  calc
    _ = put (-z₀)+put z₀ := congrArg (fun v => put v+put z₀) hOpp
    _ = -(put z₀)+put z₀ := congrArg (fun v => v+put z₀) (map_neg put z₀)
    _ = _ := neg_add_cancel _

#print axioms nativeKellerMixedBarExteriorTotalLeftOuterMiddleD_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
