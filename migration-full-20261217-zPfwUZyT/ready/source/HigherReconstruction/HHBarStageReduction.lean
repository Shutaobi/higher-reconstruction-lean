import HigherReconstruction.HHBarStagePrescribed
import HigherReconstruction.HHRebaseIso

/-!
# §4: terminal strict-stage reduction, with a prescribed minimal-model isomorphism

Set c=2−d for the stage of the finite Postnikov theorem. A strict
dg quasi-isomorphism F at that stage puts both *specific* reindexed
minimal models over the same dg quotient. A separately prescribed
A∞ isomorphism has the same H⁰ map as F iff their unary composites
agree modulo boundaries on degree-zero letters. This is not equality
of the two maps in every arity, and does not require any full lift.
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

variable {T : Words k I →ₗ[k] P.Trunc c} {U : Letters k I →ₗ[k] P.Trunc c}
  {T' : Words k J →ₗ[k] P'.Trunc c} {U' : Letters k J →ₗ[k] P'.Trunc c}
  (H : P.IsTruncationModel h N T U) (H' : P'.IsTruncationModel h N' T' U')


variable (t : Transition E M) (hm : E.d₁ = 0)
  (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap)))
  (coords : Function.Bijective E.zeroCoordinates)
  (t' : Transition E' M') (hm' : E'.d₁ = 0)
  (qi' : Function.Bijective (Unary.onH (E'.d₁_unary M' t'.amap)))
  (coords' : Function.Bijective E'.zeroCoordinates)
  {φ : R ≃ₐ[k] R'}


include H H' in
theorem prescribed_iso_iff (surj : Function.Surjective N.proj) (u : Rebase.Iso φ N N') :
    AgreesAtZero F N U U' u.f ↔ φ = F.stagePhi h h p₀ p₀' (hf 0) := by
  rw [prescribed_iff h F hf p₀ p₀' H H' u.f u.gr]
  constructor
  · exact u.unique surj _
  · intro e
    rw [← e]
    exact u.h0

theorem cutBound {c : ℤ} (h : c ≤ 0) : c-1 ≤ -1 := by omega

include t hm qi coords in
theorem presented_full (P : DGSide M Q) : Function.Bijective P.projectHZero :=
  (P.hZeroEquiv t hm qi coords).bijective

noncomputable abbrev cutModel (E : Model k B R) (hm : E.d₁ = 0) (h : c ≤ 0) :=
  Cut.model E (minimal_letters E hm) (cutBound h)

noncomputable abbrev cutWindow (E : Model k B R) (hm : E.d₁ = 0) (h : c ≤ 0) :=
  Cut.window E (minimal_letters E hm) (cutBound h)

set_option maxHeartbeats 1050000 in
theorem strict_stage_reduction (u : Rebase.Iso φ (cutModel E hm h) (cutModel E' hm' h)) :
    let W := cutWindow E hm h
    let W' := cutWindow E' hm' h
    let ψ := F.stagePhi h h (presented_full t hm qi coords P)
      (presented_full t' hm' qi' coords' P') (hf 0)
    let D := Rebase.dg ψ P'
    D.IsTruncationModel h (cutModel E hm h)
      (F.alg.toLinearMap.comp (P.windowTaylor t W)) (F.alg.toLinearMap.comp (P.windowUnary t W)) ∧
    D.IsTruncationModel h (Rebase.model ψ (cutModel E' hm' h))
      (P'.windowTaylor t' W') (P'.windowUnary t' W') ∧
    (AgreesAtZero F (cutModel E hm h) (P.windowUnary t W) (P'.windowUnary t' W') u.f ↔ φ = ψ) := by
  intro W W' ψ D
  have A := (P.cutWindow_model t h hm qi).1
  have B := (P'.cutWindow_model t' h hm' qi').1
  have B₀ := presented_full t hm qi coords P
  have B₀' := presented_full t' hm' qi' coords' P'
  have both := models_common_target h F hf B₀ B₀' A B
  have onto : Function.Surjective (cutModel E hm h).proj := by
    apply Cut.proj_onto
    intro x
    obtain ⟨y,e⟩ := coords.surjective x
    exact ⟨y.val,e⟩
  exact ⟨both.1,both.2,prescribed_iso_iff h F hf B₀ B₀' A B onto u⟩

#print axioms prescribed_iso_iff
#print axioms strict_stage_reduction
end HigherReconstruction.HHBarMap.DGSide


