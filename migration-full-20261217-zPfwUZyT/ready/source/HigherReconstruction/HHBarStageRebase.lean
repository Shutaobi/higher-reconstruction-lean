import HigherReconstruction.HHBarStageModel
import HigherReconstruction.HHBarStagePhi
import HigherReconstruction.HHRebaseModel

/-!
# §4: strict comparison with different H⁰ coefficient rings

The dga, degree and multiplication do not depend on the choice of
coefficient presentation. The rebased augmentation is φ⁻¹ ∘ π′.
Using that specific φ is exactly what permits transporting the first
model and the second to a common target over the first ring.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}



variable {A' A'' R' R'' Q' Q'' : Type u} [Ring R'] [Algebra k R'] [Ring R''] [Algebra k R'']
  [Ring Q'] [Algebra k Q'] [Ring Q''] [Algebra k Q'']
  {M' : Model k A' R'} {P' : DGSide M' Q'} {M'' : Model k A'' R''} {P'' : DGSide M'' Q''}
  {c b : ℤ}


open HigherReconstruction.HHPrimitive
variable {I J B B' : Type u} {N : Model k I R} {N' : Model k J R'}
  {E : Model k B R} {E' : Model k B' R'}
  (h : c ≤ 0)


variable (F : StrictDG (P.truncW c) (P.truncD c) (P'.truncW c) (P'.truncD c))
  (hf : F.QuasiIso) (p₀ : Function.Bijective P.projectHZero)
  (p₀' : Function.Bijective P'.projectHZero)


theorem rebase_truncπ (φ : R ≃ₐ[k] R') (x : P'.Trunc c) :
    (Rebase.dg φ P').truncπ h x = φ.symm (P'.truncπ h x) := by
  obtain ⟨x,rfl⟩ := P'.projCut_surj c x
  change (Rebase.dg φ P').truncπ h ((Rebase.dg φ P').projCut c x) = _
  rw [truncπ_mk,truncπ_mk]
  rfl

theorem rebase_stage_square (x : P.Trunc c) :
    (Rebase.dg (F.stagePhi h h p₀ p₀' (hf 0)) P').truncπ h (F.alg x) = P.truncπ h x := by
  rw [rebase_truncπ,← F.stagePhi_square h h p₀ p₀' (hf 0),AlgEquiv.symm_apply_apply]

theorem rebase_model_then {T : Words k I →ₗ[k] P.Trunc c} {U : Letters k I →ₗ[k] P.Trunc c}
    (H : P.IsTruncationModel h N T U) :
    (Rebase.dg (F.stagePhi h h p₀ p₀' (hf 0)) P').IsTruncationModel h N
      (F.alg.toLinearMap.comp T) (F.alg.toLinearMap.comp U) := by
  let φ := F.stagePhi h h p₀ p₀' (hf 0)
  exact model_then (D:=Rebase.dg φ P') (P:=P) h F hf (rebase_stage_square h F hf p₀ p₀') H

theorem rebase_model (φ : R ≃ₐ[k] R') {T : Words k J →ₗ[k] P'.Trunc c}
    {U : Letters k J →ₗ[k] P'.Trunc c}
    (H : P'.IsTruncationModel h N' T U) :
    (Rebase.dg φ P').IsTruncationModel h (Rebase.model φ N') T U := by
  obtain ⟨hm,hb,h0,hg,h1,hs,hπ,hq,hu,chain,qi⟩ := H
  refine ⟨hm,hb,h0,hg,h1,hs,?_,hq,hu,chain,qi⟩
  apply LinearMap.ext
  intro z
  change (Rebase.dg φ P').truncπ h (T z) = φ.symm (N'.τ z)
  rw [rebase_truncπ]
  exact congrArg φ.symm (LinearMap.congr_fun hπ z)

theorem models_common_target {T : Words k I →ₗ[k] P.Trunc c}
    {U : Letters k I →ₗ[k] P.Trunc c} {T' : Words k J →ₗ[k] P'.Trunc c}
    {U' : Letters k J →ₗ[k] P'.Trunc c}
    (H : P.IsTruncationModel h N T U) (H' : P'.IsTruncationModel h N' T' U') :
    let φ := F.stagePhi h h p₀ p₀' (hf 0)
    let D := Rebase.dg φ P'
    D.IsTruncationModel h N (F.alg.toLinearMap.comp T) (F.alg.toLinearMap.comp U) ∧
      D.IsTruncationModel h (Rebase.model φ N') T' U' := by
  intro φ D
  exact ⟨rebase_model_then h F hf p₀ p₀' H,rebase_model h φ H'⟩

#print axioms rebase_truncπ
#print axioms rebase_stage_square
#print axioms models_common_target
end HigherReconstruction.HHBarMap.DGSide


