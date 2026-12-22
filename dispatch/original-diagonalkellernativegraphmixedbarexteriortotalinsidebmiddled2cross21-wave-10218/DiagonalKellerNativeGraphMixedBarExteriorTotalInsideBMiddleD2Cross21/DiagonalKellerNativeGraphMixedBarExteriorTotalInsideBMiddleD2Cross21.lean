import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21
import HigherReconstruction.DiagonalKellerNativeHochBarSideAddPhase21

/-! The original pure-B versus middle unary cancellation. The
middle operation changes the original B offset from |A|+m to
|A|+(m+1), so each B unary/merge occurrence is read at phase
one higher, in the same list order. Both final cells are the
same native (A,m+1,B-target) cell; the P_F phase is unchanged. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedInternalBMiddleD_phase_lists21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) :
    let V := nativeKellerMixedInternalFaceMiddleD21 F I
    let d := nativeHochDeg31 I.aPrefix+I.middleDegree
    let d' := nativeHochDeg31 V.target.aPrefix+V.target.middleDegree
    nativeKellerBarSideUnaryFaces21 M V.target.bSuffix d' =
      (nativeKellerBarSideUnaryFaces21 M I.bSuffix d).map (nativeKellerBarSideFaceTwist21 M 1) ∧
    nativeKellerBarSideMergeFaces21 M V.target.bSuffix d' =
      (nativeKellerBarSideMergeFaces21 M I.bSuffix d).map (nativeKellerBarSideFaceTwist21 M 1) := by
  intro V d d'
  have e : d'=1+d := by
    change nativeHochDeg31 I.aPrefix+(I.middleDegree+1)=1+(nativeHochDeg31 I.aPrefix+I.middleDegree)
    omega
  exact ⟨(congrArg (nativeKellerBarSideUnaryFaces21 M I.bSuffix) e).trans
      (nativeKellerBarSideUnaryFaces_addPhase21 M I.bSuffix 1 d),
    (congrArg (nativeKellerBarSideMergeFaces21 M I.bSuffix) e).trans
      (nativeKellerBarSideMergeFaces_addPhase21 M I.bSuffix 1 d)⟩

theorem nativeKellerMixedInternalBMiddleD_cross21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (B : NativeKellerBarSideFace21 M I.bSuffix) :
    let U := nativeKellerMixedInternalFaceFromB21 F I B
    let V := nativeKellerMixedInternalFaceMiddleD21 F I
    let MB := nativeKellerMixedInternalFaceMiddleD21 F U.target
    let BM := nativeKellerMixedInternalFaceFromB21 F V.target (nativeKellerBarSideFaceTwist21 M 1 B)
    MB.linear.comp U.linear = -(BM.linear.comp V.linear) := by
  intro U V MB BM
  apply TensorProduct.ext'
  intro x q
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let P' := (M.hom I.cutB (F.obj I.cutA)).X (I.middleDegree+1)
  let A := nativeHochTensor31 L I.aPrefix
  let hA : A →ₗ[k] A := LinearMap.id
  let hP : P →ₗ[k] P := LinearMap.id
  let hP' : P' →ₗ[k] P' := LinearMap.id
  let enter := TensorProduct.mk k A (P ⊗[k] nativeHochTensor31 M I.bSuffix) x
  have h : (MB.linear.comp U.linear).comp enter = -((BM.linear.comp V.linear).comp enter) := by
    apply TensorProduct.ext'
    intro z y
    let dz := (M.hom I.cutB (F.obj I.cutA)).d I.middleDegree z
    let z' := twist (nativeHochDeg31 I.aPrefix) dz
    let y' := B.linear y
    let B' := (nativeKellerBarSideFaceTwist21 M 1 B).linear
    let w := x ⊗ₜ[k] (z ⊗ₜ[k] y)
    have hB : U.linear w=x ⊗ₜ[k] (z ⊗ₜ[k] y') :=
      (TensorProduct.map_tmul hA (TensorProduct.map hP B.linear) x (z ⊗ₜ[k] y)).trans
        (congrArg (fun t => x ⊗ₜ[k] t) (TensorProduct.map_tmul hP B.linear z y))
    have hM : V.linear w=x ⊗ₜ[k] (z' ⊗ₜ[k] y) :=
      nativeKellerMixedMiddleTensorD_pure21 F I.aPrefix I.bSuffix x z y
    have hBM : MB.linear (U.linear w)=x ⊗ₜ[k] (z' ⊗ₜ[k] y') :=
      (congrArg MB.linear hB).trans (nativeKellerMixedMiddleTensorD_pure21 F I.aPrefix B.target x z y')
    have hNeg : B' y= -y' := by
      change (twist 1 B.linear) y= -y'
      simp only [twist,if_neg (show (1 : ℤ)%2≠0 by decide),LinearMap.neg_apply]
      rfl
    have hMB : BM.linear (V.linear w)=x ⊗ₜ[k] (z' ⊗ₜ[k] B' y) :=
      (congrArg BM.linear hM).trans
        ((TensorProduct.map_tmul hA (TensorProduct.map hP' B') x (z' ⊗ₜ[k] y)).trans
          (congrArg (fun t => x ⊗ₜ[k] t) (TensorProduct.map_tmul hP' B' z' y)))
    have hOpp : BM.linear (V.linear w)= -(x ⊗ₜ[k] (z' ⊗ₜ[k] y')) :=
      hMB.trans ((congrArg (fun t => x ⊗ₜ[k] (z' ⊗ₜ[k] t)) hNeg).trans (by
        rw [TensorProduct.tmul_neg,TensorProduct.tmul_neg]))
    change MB.linear (U.linear w)= -(BM.linear (V.linear w))
    exact hBM.trans ((neg_neg _).symm.trans (congrArg Neg.neg hOpp.symm))
  exact LinearMap.congr_fun h q

private theorem totalInsideBMiddle_carry21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (J : NativeKellerMixedInternalFace21 F I) (j r : ℤ)
    (o : (L.hom a₁ a).X j) (x : NativeGraphKellerCellInput21 F I) (y : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorCarryInside21 F a b I J j r (o ⊗ₜ[k] (x ⊗ₜ[k] y)) =
      o ⊗ₜ[k] ((J.linear x) ⊗ₜ[k] y) := by
  simp only [nativeKellerMixedBarExteriorCarryInside21,TensorProduct.map_tmul,LinearMap.id_apply]

private theorem totalInsideBMiddle_twice21 {X Y Z : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]
    (j : ℤ) (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z) (x : X) :
    (twist j g) ((twist j f) x)=g (f x) := by
  by_cases h : j%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply,map_neg,neg_neg]

theorem nativeKellerMixedBarExteriorTotalInsideBMiddleD_cross21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (B : NativeKellerBarSideFace21 M i.inner.bSuffix) :
    let U := nativeKellerMixedInternalFaceFromB21 F i.inner B
    let V := nativeKellerMixedInternalFaceMiddleD21 F i.inner
    let Pafter := nativeKellerMixedInternalFaceMiddleD21 F U.target
    let Bafter := nativeKellerMixedInternalFaceFromB21 F V.target (nativeKellerBarSideFaceTwist21 M 1 B)
    let fB := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let fP := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i V
    let fBP := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fB.target Pafter
    let fPB := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fP.target Bafter
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fBP).comp fB.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fPB).comp fP.linear=0 := by
  intro U V Pafter Bafter fB fP fBP fPB
  let I := i.inner
  let j := i.leftDegree
  let r := i.rightDegree
  let b₀ := nativeKellerMixedBarExteriorCarryInside21 F a b I U j r
  let p₀ := nativeKellerMixedBarExteriorCarryInside21 F a b I V j r
  let p₁ := nativeKellerMixedBarExteriorCarryInside21 F a b U.target Pafter j r
  let b₁ := nativeKellerMixedBarExteriorCarryInside21 F a b V.target Bafter j r
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o v z w y x
  let q : NativeGraphKellerCellInput21 F I :=
    nativeHochPureTensor31 (L:=L) I.aPrefix v ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix w)
  let O := (L.hom i.leftEnd a).X j
  let R := (M.hom b i.rightEnd).X r
  let E := NativeGraphKellerCellInput21 F Bafter.target
  let pack : E →ₗ[k] NativeKellerMixedBarExteriorCell21 F a b Bafter.target j r :=
    (TensorProduct.mk k O (E ⊗[k] R) o).comp ((TensorProduct.mk k E R).flip y)
  have hBP : p₁ (b₀ x)=pack (Pafter.linear (U.linear q)) :=
    (congrArg p₁ (totalInsideBMiddle_carry21 F a b I U j r o q y)).trans
      (totalInsideBMiddle_carry21 F a b U.target Pafter j r o (U.linear q) y)
  have hPB : b₁ (p₀ x)=pack (Bafter.linear (V.linear q)) :=
    (congrArg b₁ (totalInsideBMiddle_carry21 F a b I V j r o q y)).trans
      (totalInsideBMiddle_carry21 F a b V.target Bafter j r o (V.linear q) y)
  have hInner : Pafter.linear (U.linear q)= -(Bafter.linear (V.linear q)) :=
    LinearMap.congr_fun (nativeKellerMixedInternalBMiddleD_cross21 F I B) q
  have hSign : fBP.linear (fB.linear x)= -(fPB.linear (fP.linear x)) := by
    calc
      _ = p₁ (b₀ x) := totalInsideBMiddle_twice21 j b₀ p₁ x
      _ = pack (Pafter.linear (U.linear q)) := hBP
      _ = pack (-(Bafter.linear (V.linear q))) := congrArg pack hInner
      _ = -(pack (Bafter.linear (V.linear q))) := map_neg pack _
      _ = -(b₁ (p₀ x)) := congrArg Neg.neg hPB.symm
      _ = _ := congrArg Neg.neg (totalInsideBMiddle_twice21 j p₀ b₁ x).symm
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b ((n+1)+1) fPB.target
  let x₁ := fPB.linear (fP.linear x)
  change put (fBP.linear (fB.linear x))+put x₁=0
  calc
    _ = put (-x₁)+put x₁ := congrArg (fun q => put q+put x₁) hSign
    _ = -(put x₁)+put x₁ := congrArg (fun q => q+put x₁) (map_neg put x₁)
    _ = _ := neg_add_cancel _

#print axioms nativeKellerMixedInternalBMiddleD_phase_lists21
#print axioms nativeKellerMixedInternalBMiddleD_cross21
#print axioms nativeKellerMixedBarExteriorTotalInsideBMiddleD_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
