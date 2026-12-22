import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! The double occurrence of the actual unary at the unsuspended
P_F slot. Both orders here are the same original middle face:
its only change is m→m+1→m+2, and its two exterior phases
are equal. This does not claim any other two-face cancellation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalMiddleSquare_rawCell21 {b₀ : T} {a₁ : S}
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
  let hO : (L.hom a₁ a).X j →ₗ[k] (L.hom a₁ a).X j := LinearMap.id
  let hR : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r := LinearMap.id
  have h : U.linear X=A ⊗ₜ[k] (twist (nativeHochDeg31 I.aPrefix) dz ⊗ₜ[k] B) :=
    nativeKellerMixedMiddleTensorD_pure21 F I.aPrefix I.bSuffix A z B
  exact (TensorProduct.map_tmul hO (TensorProduct.map U.linear hR) o (X ⊗ₜ[k] y)).trans
    (congrArg (fun q => o ⊗ₜ[k] q)
      ((TensorProduct.map_tmul U.linear hR X y).trans (congrArg (fun q => q ⊗ₜ[k] y) h)))

private theorem totalMiddleSquare_signed21 {X Y Z : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]
    (j : ℤ) (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z) (x : X)
    (h : g (f x)=0) : (twist j g) ((twist j f) x)=0 := by
  by_cases e : j%2=0
  · simpa only [twist,if_pos e] using h
  · simp only [twist,if_neg e,LinearMap.neg_apply,map_neg,neg_neg,h]

theorem nativeKellerMixedBarExteriorTotalMiddleD_square21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    let U := nativeKellerMixedInternalFaceMiddleD21 F i.inner
    let V := nativeKellerMixedInternalFaceMiddleD21 F U.target
    let f := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let g := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f.target V
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b g).comp f.linear=0 := by
  intro U V f g
  let I := i.inner
  let j := i.leftDegree
  let r := i.rightDegree
  let d₀ := nativeKellerMixedBarExteriorCarryInside21 F a b I U j r
  let d₁ := nativeKellerMixedBarExteriorCarryInside21 F a b U.target V j r
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o aT z bT y x
  let A := nativeHochPureTensor31 (L:=L) I.aPrefix aT
  let B := nativeHochPureTensor31 (L:=M) I.bSuffix bT
  let P := M.hom I.cutB (F.obj I.cutA)
  let m := I.middleDegree
  let α := nativeHochDeg31 I.aPrefix
  let dz := P.d m z
  let z₁ := twist α dz
  let x₁ : NativeKellerMixedBarExteriorCell21 F a b U.target j r :=
    o ⊗ₜ[k] ((A ⊗ₜ[k] (z₁ ⊗ₜ[k] B)) ⊗ₜ[k] y)
  have h₀ : d₀ x=x₁ := totalMiddleSquare_rawCell21 F a b I j r o A z B y
  have h₁ : d₁ x₁=o ⊗ₜ[k] ((A ⊗ₜ[k] (twist α (P.d (m+1) z₁) ⊗ₜ[k] B)) ⊗ₜ[k] y) :=
    totalMiddleSquare_rawCell21 F a b U.target j r o A z₁ B y
  have hδ : P.d (m+1) z₁=0 :=
    (twist_map (P.d (m+1)) α dz).trans
      ((congrArg (twist α) (P.dd m z)).trans (by by_cases e : α%2=0 <;> simp [twist,e]))
  have hZero : twist α (P.d (m+1) z₁)=0 :=
    (congrArg (twist α) hδ).trans (by by_cases e : α%2=0 <;> simp [twist,e])
  have hRaw : d₁ (d₀ x)=0 :=
    (congrArg d₁ h₀).trans (h₁.trans (by simp only [hZero,TensorProduct.zero_tmul,TensorProduct.tmul_zero]))
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b ((n+1)+1) g.target
  change put ((twist j d₁) ((twist j d₀) x))=0
  exact (congrArg put (totalMiddleSquare_signed21 j d₀ d₁ x hRaw)).trans (map_zero put)

#print axioms nativeKellerMixedBarExteriorTotalMiddleD_square21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
