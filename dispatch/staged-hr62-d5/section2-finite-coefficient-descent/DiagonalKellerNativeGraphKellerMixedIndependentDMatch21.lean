import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedIndependentDMatchPure21

/-! Extend the actual comparison on pure A/P_F/B tensors to
every coefficient of the unchanged mixed Hom product. This is
linear tensor extensionality on the original modules, not a
basis expansion or a derived equivalence. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedIndependentD_match21 (q : ℤ)
    (C₀ : NativeGraphMixedCoeffs21 F (q+1)) :
    let R := (nativeGraphEndpointSplit21 F (q+1)).symm (0,(0,C₀))
    let D := (nativeHochActualTensorCochain31 (glue F)).d (q+1) R
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2)
    nativeKellerMixedSignedHomEquiv21 F (q+1) ((nativeGraphEndpointSplit21 F ((q+1)+1) D).2.2) =
      nativeKellerMixedIndependentD21 F q C := by
  intro R D C
  funext b a I
  rcases I with ⟨a₀,b₀,v,p,u⟩
  let I : NativeGraphKellerIndex21 b a := ⟨a₀,b₀,v,p,u⟩
  let VA := nativeHochTensor31 L v
  let P := (M.hom b₀ (F.obj a₀)).X p
  let VB := nativeHochTensor31 M u
  let V := (M.hom b (F.obj a)).X (nativeGraphKellerCellOutDegree21 I (q+1))
  let f : (VA ⊗[k] (P ⊗[k] VB)) →ₗ[k] V :=
    nativeKellerMixedSignedHomEquiv21 F (q+1) ((nativeGraphEndpointSplit21 F ((q+1)+1) D).2.2) b a I
  let g : (VA ⊗[k] (P ⊗[k] VB)) →ₗ[k] V := nativeKellerMixedIndependentD21 F q C b a I
  change f=g
  apply TensorProduct.ext'
  intro X Y
  let T := (TensorProduct.mk k VA (P ⊗[k] VB)).flip Y
  have hA : f.comp T=g.comp T := by
    apply nativeHochTensor_ext31 (L:=L) v
    intro x
    let X₀ := nativeHochPureTensor31 (L:=L) v x
    let T₀ := TensorProduct.mk k VA (P ⊗[k] VB) X₀
    have hPB : f.comp T₀=g.comp T₀ := by
      apply TensorProduct.ext'
      intro z b
      let T₁ := TensorProduct.mk k P VB z
      have hB : (f.comp T₀).comp T₁=(g.comp T₀).comp T₁ := by
        apply nativeHochTensor_ext31 (L:=M) u
        intro y
        exact nativeKellerMixedIndependentD_matchPure21 F C₀ v u x z y
      exact LinearMap.congr_fun hB b
    exact LinearMap.congr_fun hPB Y
  exact LinearMap.congr_fun hA X

#print axioms nativeKellerMixedIndependentD_match21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
