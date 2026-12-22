import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! The whole pure-A versus middle-unary pair family in the
original interior. The A operation is any typed native A-side
face (in particular either actual unary or actual merge slot).
It acts only on A and raises its suspended degree by one; the
middle operation uses the same P_F differential in both orders.
The two final native indices agree without a total-degree cast. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedInternalAMiddleD_cross21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (A : NativeKellerBarSideFace21 L I.aPrefix) :
    let U := nativeKellerMixedInternalFaceFromA21 F I A
    let V := nativeKellerMixedInternalFaceMiddleD21 F I
    let MA := nativeKellerMixedInternalFaceMiddleD21 F U.target
    let AM := nativeKellerMixedInternalFaceFromA21 F V.target A
    MA.linear.comp U.linear = -(AM.linear.comp V.linear) := by
  intro U V MA AM
  apply TensorProduct.ext'
  intro x q
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let B := nativeHochTensor31 M I.bSuffix
  let enter := TensorProduct.mk k (nativeHochTensor31 L I.aPrefix) (P ⊗[k] B) x
  have h : (MA.linear.comp U.linear).comp enter = -((AM.linear.comp V.linear).comp enter) := by
    apply TensorProduct.ext'
    intro z y
    let dz := (M.hom I.cutB (F.obj I.cutA)).d I.middleDegree z
    let d := nativeHochDeg31 I.aPrefix
    let d' := nativeHochDeg31 A.target
    let x' := A.linear x
    let w := x ⊗ₜ[k] (z ⊗ₜ[k] y)
    have hA : U.linear w=x' ⊗ₜ[k] (z ⊗ₜ[k] y) :=
      TensorProduct.map_tmul A.linear LinearMap.id x (z ⊗ₜ[k] y)
    have hM : V.linear w=x ⊗ₜ[k] (twist d dz ⊗ₜ[k] y) :=
      nativeKellerMixedMiddleTensorD_pure21 F I.aPrefix I.bSuffix x z y
    have hAM : MA.linear (U.linear w)=x' ⊗ₜ[k] (twist d' dz ⊗ₜ[k] y) :=
      (congrArg MA.linear hA).trans (nativeKellerMixedMiddleTensorD_pure21 F A.target I.bSuffix x' z y)
    have hMA : AM.linear (V.linear w)=x' ⊗ₜ[k] (twist d dz ⊗ₜ[k] y) :=
      (congrArg AM.linear hM).trans (TensorProduct.map_tmul A.linear LinearMap.id x (twist d dz ⊗ₜ[k] y))
    have hSign : twist d' dz= -(twist d dz) := by
      calc
        _ = twist (d+1) dz := congrArg (fun j : ℤ => twist j dz) A.rises
        _ = _ := by rw [twist_succ]
    change MA.linear (U.linear w)= -(AM.linear (V.linear w))
    calc
      _ = x' ⊗ₜ[k] (twist d' dz ⊗ₜ[k] y) := hAM
      _ = x' ⊗ₜ[k] ((-(twist d dz)) ⊗ₜ[k] y) := congrArg (fun p => x' ⊗ₜ[k] (p ⊗ₜ[k] y)) hSign
      _ = -(x' ⊗ₜ[k] (twist d dz ⊗ₜ[k] y)) := by rw [TensorProduct.neg_tmul,TensorProduct.tmul_neg]
      _ = _ := congrArg Neg.neg hMA.symm
  exact LinearMap.congr_fun h q

private theorem totalInsideAMiddle_carry21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (J : NativeKellerMixedInternalFace21 F I) (j r : ℤ)
    (o : (L.hom a₁ a).X j) (x : NativeGraphKellerCellInput21 F I) (y : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorCarryInside21 F a b I J j r (o ⊗ₜ[k] (x ⊗ₜ[k] y)) =
      o ⊗ₜ[k] ((J.linear x) ⊗ₜ[k] y) := by
  simp only [nativeKellerMixedBarExteriorCarryInside21,TensorProduct.map_tmul,LinearMap.id_apply]

private theorem totalInsideAMiddle_twice21 {X Y Z : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]
    (j : ℤ) (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z) (x : X) :
    (twist j g) ((twist j f) x)=g (f x) := by
  by_cases h : j%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply,map_neg,neg_neg]

theorem nativeKellerMixedBarExteriorTotalInsideAMiddleD_cross21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (A : NativeKellerBarSideFace21 L i.inner.aPrefix) :
    let U := nativeKellerMixedInternalFaceFromA21 F i.inner A
    let V := nativeKellerMixedInternalFaceMiddleD21 F i.inner
    let Pafter := nativeKellerMixedInternalFaceMiddleD21 F U.target
    let Aafter := nativeKellerMixedInternalFaceFromA21 F V.target A
    let fA := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let fP := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i V
    let fAP := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fA.target Pafter
    let fPA := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fP.target Aafter
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fAP).comp fA.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fPA).comp fP.linear=0 := by
  intro U V Pafter Aafter fA fP fAP fPA
  let I := i.inner
  let j := i.leftDegree
  let r := i.rightDegree
  let a₀ := nativeKellerMixedBarExteriorCarryInside21 F a b I U j r
  let p₀ := nativeKellerMixedBarExteriorCarryInside21 F a b I V j r
  let p₁ := nativeKellerMixedBarExteriorCarryInside21 F a b U.target Pafter j r
  let a₁ := nativeKellerMixedBarExteriorCarryInside21 F a b V.target Aafter j r
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o v z w y x
  let q : NativeGraphKellerCellInput21 F I :=
    nativeHochPureTensor31 (L:=L) I.aPrefix v ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix w)
  let O := (L.hom i.leftEnd a).X j
  let R := (M.hom b i.rightEnd).X r
  let E := NativeGraphKellerCellInput21 F Aafter.target
  let pack : E →ₗ[k] NativeKellerMixedBarExteriorCell21 F a b Aafter.target j r :=
    (TensorProduct.mk k O (E ⊗[k] R) o).comp ((TensorProduct.mk k E R).flip y)
  have hAP : p₁ (a₀ x)=pack (Pafter.linear (U.linear q)) :=
    (congrArg p₁ (totalInsideAMiddle_carry21 F a b I U j r o q y)).trans
      (totalInsideAMiddle_carry21 F a b U.target Pafter j r o (U.linear q) y)
  have hPA : a₁ (p₀ x)=pack (Aafter.linear (V.linear q)) :=
    (congrArg a₁ (totalInsideAMiddle_carry21 F a b I V j r o q y)).trans
      (totalInsideAMiddle_carry21 F a b V.target Aafter j r o (V.linear q) y)
  have hInner : Pafter.linear (U.linear q)= -(Aafter.linear (V.linear q)) :=
    LinearMap.congr_fun (nativeKellerMixedInternalAMiddleD_cross21 F I A) q
  have hSign : fAP.linear (fA.linear x)= -(fPA.linear (fP.linear x)) := by
    calc
      _ = p₁ (a₀ x) := totalInsideAMiddle_twice21 j a₀ p₁ x
      _ = pack (Pafter.linear (U.linear q)) := hAP
      _ = pack (-(Aafter.linear (V.linear q))) := congrArg pack hInner
      _ = -(pack (Aafter.linear (V.linear q))) := map_neg pack _
      _ = -(a₁ (p₀ x)) := congrArg Neg.neg hPA.symm
      _ = _ := congrArg Neg.neg (totalInsideAMiddle_twice21 j p₀ a₁ x).symm
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b ((n+1)+1) fPA.target
  let x₁ := fPA.linear (fP.linear x)
  change put (fAP.linear (fA.linear x))+put x₁=0
  calc
    _ = put (-x₁)+put x₁ := congrArg (fun q => put q+put x₁) hSign
    _ = -(put x₁)+put x₁ := congrArg (fun q => q+put x₁) (map_neg put x₁)
    _ = _ := neg_add_cancel _

#print axioms nativeKellerMixedInternalAMiddleD_cross21
#print axioms nativeKellerMixedBarExteriorTotalInsideAMiddleD_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
