import HigherReconstruction.HHBarStrictStage

/-!
# §4: recovering the specified algebra homomorphism from a stage map

The stage map need not be obtained from an arrow of full dg algebras.
The zeroth restriction is identified canonically with the source and
target cohomology algebras; this operation respects composition.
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


namespace StrictDG
variable {c' c'' a : ℤ}
  (F : StrictDG (P.truncW c) (P.truncD c) (P'.truncW c') (P'.truncD c'))
  (G : StrictDG (P'.truncW c') (P'.truncD c') (P''.truncW c'') (P''.truncD c''))
  (h : c ≤ b) (h' : c' ≤ b) (h'' : c'' ≤ b)


variable (hc : c ≤ 0) (hc' : c' ≤ 0) (hc'' : c'' ≤ 0)


theorem zero_stage_bijective (J : StrictDG (P.truncW 0) (P.truncD 0)
    (P'.truncW 0) (P'.truncD 0)) :
    Function.Bijective J.alg ↔ Function.Bijective (J.onH 0) := by
  refine (Function.Bijective.of_comp_iff' P'.zero_trunc_class_bijective _).symm.trans ?_
  rw [show P'.zero_trunc_class ∘ J.alg = J.onH 0 ∘ P.zero_trunc_class from rfl]
  exact Function.Bijective.of_comp_iff _ P.zero_trunc_class_bijective

noncomputable def stageZeroHom : P.HZero →ₐ[k] P'.HZero :=
  P'.truncZero.symm.toAlgHom.comp ((F.restrictStage hc').alg.comp P.truncZero.toAlgHom)

theorem stageZeroHom_apply (x : P.HZero) :
    F.stageZeroHom hc' x = P'.truncZero.symm ((F.restrictStage hc').alg (P.truncZero x)) := rfl

theorem stageZeroHom_comp : (F.thenMap G).stageZeroHom hc'' =
    (G.stageZeroHom hc'').comp (F.stageZeroHom hc') := by
  apply AlgHom.ext
  intro x
  rw [AlgHom.comp_apply,stageZeroHom_apply,stageZeroHom_apply,
    stageZeroHom_apply,AlgEquiv.apply_symm_apply,restrictStage_comp F G hc' hc'']
  rfl

theorem stageZeroHom_project (J : StrictDG P.weight P.dQ P'.weight P'.dQ) :
    (J.project c).stageZeroHom hc = J.zeroHom := by
  rw [stageZeroHom,restrictStage_project]
  rfl

theorem stageZeroHom_natural (x : P.Trunc c) :
    F.stageZeroHom hc' (P.truncZero.symm (P.cutMap hc x)) =
      P'.truncZero.symm (P'.cutMap hc' (F.alg x)) := by
  rw [stageZeroHom_apply,AlgEquiv.apply_symm_apply]
  exact congrArg P'.truncZero.symm (congrArg (fun a => a.alg x) (F.restrictStage_square hc hc'))

theorem stageZeroHom_restrict (hb : b ≤ 0) :
    (F.restrictStage h').stageZeroHom hb = F.stageZeroHom (h'.trans hb) := by
  rw [stageZeroHom,restrictStage_trans]
  rfl

include hc in
theorem stageZeroHom_bijective_iff :
    Function.Bijective (F.stageZeroHom hc') ↔ Function.Bijective (F.onH 0) := by
  change Function.Bijective (P'.truncZero.symm ∘ ((F.restrictStage hc').alg ∘ P.truncZero)) ↔ _
  rw [Function.Bijective.of_comp_iff' P'.truncZero.symm.bijective,
    Function.Bijective.of_comp_iff _ P.truncZero.bijective,zero_stage_bijective,
    F.restrictStage_H_iff hc hc' 0 (le_refl _)]

include hc in
noncomputable def stageZeroEquiv (is0 : Function.Bijective (F.onH 0)) : P.HZero ≃ₐ[k] P'.HZero :=
  AlgEquiv.ofBijective (F.stageZeroHom hc') ((F.stageZeroHom_bijective_iff hc hc').mpr is0)

#print axioms stageZeroHom_comp
#print axioms stageZeroHom_project
#print axioms stageZeroHom_natural
#print axioms stageZeroHom_restrict
#print axioms stageZeroEquiv
end StrictDG
end HigherReconstruction.HHBarMap.DGSide


