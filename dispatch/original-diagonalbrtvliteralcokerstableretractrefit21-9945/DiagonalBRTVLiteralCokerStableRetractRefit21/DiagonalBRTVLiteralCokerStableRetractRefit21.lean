import HigherReconstruction.DiagonalBRTVLiteralGrSplitParityCoker21
import HigherReconstruction.DiagonalBRTVActualAmbientPresentationOfDepth31

/-! Conjugate a given stable retraction to the same original Coker
labels using ordinary endpoint isomorphisms. The projective factor
is the very same witness N. No stable arrow is assumed to be an
ordinary retraction and no geometric category is constructed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
universe u

theorem literalOriginalCokerStableRetract_refit21
    {R : Type u} [CommRing R] {A' A B B' : Coh R}
    (eA : A'.M ≃ₗ[R] A.M) (eB : B'.M ≃ₗ[R] B.M)
    (h : literalOriginalCokerStableRetract21 A B) :
    literalOriginalCokerStableRetract21 A' B' := by
  obtain ⟨i,p,N,hN,a,b,hab⟩ := h
  let I₀ : A'.M →ₗ[R] B'.M := eB.symm.toLinearMap.comp (i.comp eA.toLinearMap)
  let P₀ : B'.M →ₗ[R] A'.M := eA.symm.toLinearMap.comp (p.comp eB.toLinearMap)
  let a₀ : A'.M →ₗ[R] N.M := a.comp eA.toLinearMap
  let b₀ : N.M →ₗ[R] A'.M := eA.symm.toLinearMap.comp b
  refine ⟨I₀,P₀,N,hN,a₀,b₀,?_⟩
  apply LinearMap.ext
  intro x
  have hx : p (i (eA x)) - eA x = b (a (eA x)) := LinearMap.congr_fun hab (eA x)
  calc
    _ = eA.symm (p (eB (eB.symm (i (eA x))))) - x := rfl
    _ = eA.symm (p (i (eA x))) - x :=
      congrArg (fun y : B.M => eA.symm (p y) - x) (eB.apply_symm_apply (i (eA x)))
    _ = eA.symm (p (i (eA x))) - eA.symm (eA x) :=
      congrArg (fun z : A'.M => eA.symm (p (i (eA x))) - z) (eA.symm_apply_apply x).symm
    _ = eA.symm (p (i (eA x)) - eA x) := (map_sub eA.symm _ _).symm
    _ = _ := congrArg (fun z : A.M => eA.symm z) hx

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F)

theorem literalCokerGrSplit_zero_of_refitStableRetract21 [Fintype I]
    (aAff : Affine F) {Q T : Z2.Label F} {A B : Coh R}
    (eQ : (s.entryCok Q.down).M ≃ₗ[R] A.M)
    (eT : (s.entryCok T.down).M ≃ₗ[R] B.M)
    (h : literalOriginalCokerStableRetract21 A B) :
    (Z2.literal (algebraMap k (P k I)) F).dg.GrSplit Q T 0 :=
  (s.literalGrSplit_zero_iff_actualCokerRetract21 (Q:=Q) (T:=T) aAff.nonzerodivisor).mpr
    (literalOriginalCokerStableRetract_refit21 eQ eT h)

theorem literalOrdinaryCokerCoverOfMCMDepth21 [Fintype I] [IsLocalRing R] (aAff : Affine F)
    (d : ℕ) (hcard : Fintype.card I = d + 1) (A : Coh R)
    (hA : Subsingleton A.M ∨ Depth.AtLeast R A.M d) :
    ∃ Q : Z2.Label F, Nonempty ((s.entryCok Q.down).M ≃ₗ[R] A.M) := by
  obtain ⟨T⟩ : Nonempty (s.AmbientPresentationOfCoh31 A) := by
    rcases hA with hz | hm
    · exact ambientPresentationOfZero31 s A hz
    · exact ambientPresentationOfDepth31 s aAff d hcard A hm
  exact actualEntryCokOfAmbientPresentation31 s A T

#print axioms literalOriginalCokerStableRetract_refit21
#print axioms literalCokerGrSplit_zero_of_refitStableRetract21
#print axioms literalOrdinaryCokerCoverOfMCMDepth21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
