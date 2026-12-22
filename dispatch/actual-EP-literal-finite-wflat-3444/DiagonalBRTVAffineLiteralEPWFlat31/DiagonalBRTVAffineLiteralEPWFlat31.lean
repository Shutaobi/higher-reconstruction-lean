import HigherReconstruction.DiagonalBRTVAffine
import HigherReconstruction.DiagonalBRTVMatrixArrow

/-! E/P §2.6 use the w-flat exact category for the literal cokernel.
On the actual affine Cartier fibre w = F acts injectively on both
finite-projective cells, with no extra flatness assumption on R. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.EPAffine31
open FormalDiagonalHessian PointRecovery.Morita
universe u v
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

theorem epProjective_regularScalar31 [Module.Projective R M] (w : R)
    (h : Function.Injective (fun r : R => w*r)) :
    Function.Injective (fun m : M => w • m) := by
  obtain ⟨i,hi⟩ := (inferInstance : Module.Projective R M).out
  intro x y e
  have hxy : i x = i y := by
    ext j
    apply h
    have e' := congrArg (fun m : M => i m j) e
    simpa only [map_smul,Finsupp.smul_apply,smul_eq_mul] using e'
  exact (hi x).symm.trans ((congrArg (Finsupp.linearCombination R (id : M → M)) hxy).trans (hi y))

variable {k : Type u} [Field k] {I : Type u} [Fintype I] {F : P k I}

theorem epLiteralAffineFiniteMF_wFlat31 (a : Affine F) (T : Z2.FiniteMF (P k I) F) :
    Function.Injective (fun x : T.E => F • x) ∧
      Function.Injective (fun y : T.O => F • y) :=
  ⟨epProjective_regularScalar31 F a.nonzerodivisor,epProjective_regularScalar31 F a.nonzerodivisor⟩

theorem epLiteralAffineFactor_wFlat31 (a : Affine F) (Q : Z2.Factor (P k I) F) :
    Function.Injective (fun x : Q.size.part (P k I) 0 => F • x) ∧
      Function.Injective (fun y : Q.size.part (P k I) (-1) => F • y) :=
  epLiteralAffineFiniteMF_wFlat31 a Q.underlying

#print axioms epProjective_regularScalar31
#print axioms epLiteralAffineFiniteMF_wFlat31
#print axioms epLiteralAffineFactor_wFlat31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.EPAffine31
end
