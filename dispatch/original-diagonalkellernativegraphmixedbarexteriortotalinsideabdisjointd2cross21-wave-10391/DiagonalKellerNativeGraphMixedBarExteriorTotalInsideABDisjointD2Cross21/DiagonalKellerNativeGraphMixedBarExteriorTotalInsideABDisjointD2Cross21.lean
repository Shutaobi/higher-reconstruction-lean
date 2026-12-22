import HigherReconstruction.DiagonalKellerNativeHochBarSideAddPhase21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftSeamLeibnizSuccessor21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! Pure A against pure B on the literal two-face exterior total.
A raises the suspended prefix degree by one, so the actual B
successor has the phase-one sign. The middle P slot is unchanged.
This applies to all four unary/merge cross combinations, but not
to either A/P or P/B seam. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedInternalAB_disjointCross21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁)
    (A : NativeKellerBarSideFace21 L I.aPrefix) (B : NativeKellerBarSideFace21 M I.bSuffix) :
    let U := nativeKellerMixedInternalFaceFromA21 F I A
    let V := nativeKellerMixedInternalFaceFromB21 F I B
    let Bafter := nativeKellerMixedInternalFaceFromB21 F U.target (nativeKellerBarSideFaceTwist21 M 1 B)
    let Aafter := nativeKellerMixedInternalFaceFromA21 F V.target A
    Bafter.linear.comp U.linear= -(Aafter.linear.comp V.linear) := by
  intro U V Bafter Aafter
  apply TensorProduct.ext'
  intro x q
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let BS := nativeHochTensor31 M I.bSuffix
  let enter := TensorProduct.mk k (nativeHochTensor31 L I.aPrefix) (P ⊗[k] BS) x
  have hb : (Bafter.linear.comp U.linear).comp enter = -((Aafter.linear.comp V.linear).comp enter) := by
    apply TensorProduct.ext'
    intro z y
    let x' := A.linear x
    let y' := B.linear y
    let B' := (nativeKellerBarSideFaceTwist21 M 1 B).linear
    let w := x ⊗ₜ[k] (z ⊗ₜ[k] y)
    have hA : U.linear w=x' ⊗ₜ[k] (z ⊗ₜ[k] y) :=
      TensorProduct.map_tmul A.linear LinearMap.id x (z ⊗ₜ[k] y)
    have hB : V.linear w=x ⊗ₜ[k] (z ⊗ₜ[k] y') := by
      simp only [V,w,y',nativeKellerMixedInternalFaceFromB21,TensorProduct.map_tmul,LinearMap.id_apply]
    let idA' : nativeHochTensor31 L A.target →ₗ[k] nativeHochTensor31 L A.target := LinearMap.id
    let idP : P →ₗ[k] P := LinearMap.id
    have hBafter : Bafter.linear (x' ⊗ₜ[k] (z ⊗ₜ[k] y))=x' ⊗ₜ[k] (z ⊗ₜ[k] B' y) :=
      (TensorProduct.map_tmul idA' (TensorProduct.map idP B') x' (z ⊗ₜ[k] y)).trans
        (congrArg (fun t => x' ⊗ₜ[k] t) (TensorProduct.map_tmul idP B' z y))
    have hAafter : Aafter.linear (x ⊗ₜ[k] (z ⊗ₜ[k] y'))=x' ⊗ₜ[k] (z ⊗ₜ[k] y') :=
      TensorProduct.map_tmul A.linear LinearMap.id x (z ⊗ₜ[k] y')
    have hNeg : B' y= -y' := by
      change (twist (1:ℤ) B.linear) y= -(B.linear y)
      simp only [twist,if_neg (show (1:ℤ)%2≠0 by decide),LinearMap.neg_apply]
    change Bafter.linear (U.linear w)= -(Aafter.linear (V.linear w))
    calc
      _ = x' ⊗ₜ[k] (z ⊗ₜ[k] B' y) := (congrArg Bafter.linear hA).trans hBafter
      _ = x' ⊗ₜ[k] (z ⊗ₜ[k] (-y')) := congrArg (fun t => x' ⊗ₜ[k] (z ⊗ₜ[k] t)) hNeg
      _ = -(x' ⊗ₜ[k] (z ⊗ₜ[k] y')) := by rw [TensorProduct.tmul_neg,TensorProduct.tmul_neg]
      _ = _ := congrArg Neg.neg ((congrArg Aafter.linear hB).trans hAafter).symm
  exact LinearMap.congr_fun hb q

theorem nativeKellerMixedBarExteriorTotalInsideAB_disjointCross21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (A : NativeKellerBarSideFace21 L i.inner.aPrefix) (B : NativeKellerBarSideFace21 M i.inner.bSuffix) :
    let U := nativeKellerMixedInternalFaceFromA21 F i.inner A
    let V := nativeKellerMixedInternalFaceFromB21 F i.inner B
    let Bafter := nativeKellerMixedInternalFaceFromB21 F U.target (nativeKellerBarSideFaceTwist21 M 1 B)
    let Aafter := nativeKellerMixedInternalFaceFromA21 F V.target A
    let fA := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let fB := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i V
    let fAB := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fA.target Bafter
    let fBA := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fB.target Aafter
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fAB).comp fA.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fBA).comp fB.linear=0 := by
  intro U V Bafter Aafter fA fB fAB fBA
  let I := i.inner
  let j := i.leftDegree
  let r := i.rightDegree
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o v z w y x
  let q : NativeGraphKellerCellInput21 F I :=
    nativeHochPureTensor31 (L:=L) I.aPrefix v ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix w)
  let O := (L.hom i.leftEnd a).X j
  let R := (M.hom b i.rightEnd).X r
  let E := NativeGraphKellerCellInput21 F Aafter.target
  let pack : E →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b ((n+1)+1) :=
    (nativeKellerMixedBarExteriorTotalRead21 F a b ((n+1)+1) Aafter.target j r).comp
      ((TensorProduct.mk k O (E ⊗[k] R) o).comp ((TensorProduct.mk k E R).flip y))
  have hAB : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fAB (fA.linear x) =
      pack (Bafter.linear (U.linear q)) :=
    nativeKellerMixedBarExteriorTotalInsidePair_pureRead21 F a b n i U Bafter o q y
  have hBA : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fBA (fB.linear x) =
      pack (Aafter.linear (V.linear q)) :=
    nativeKellerMixedBarExteriorTotalInsidePair_pureRead21 F a b n i V Aafter o q y
  have hRaw : Bafter.linear (U.linear q)= -(Aafter.linear (V.linear q)) :=
    LinearMap.congr_fun (nativeKellerMixedInternalAB_disjointCross21 F I A B) q
  let t : E := Aafter.linear (V.linear q)
  change nativeKellerMixedBarExteriorTotalFaceRead21 F a b fAB (fA.linear x)+
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b fBA (fB.linear x)=0
  calc
    _ = pack (-t)+pack t := congrArg₂ (fun l q => l+q) (hAB.trans (congrArg pack hRaw)) hBA
    _ = _ := by rw [map_neg,neg_add_cancel]

#print axioms nativeKellerMixedInternalAB_disjointCross21
#print axioms nativeKellerMixedBarExteriorTotalInsideAB_disjointCross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
