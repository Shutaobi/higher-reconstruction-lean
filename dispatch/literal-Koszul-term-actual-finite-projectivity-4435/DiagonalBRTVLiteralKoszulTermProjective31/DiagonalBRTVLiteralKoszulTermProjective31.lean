import HigherReconstruction.DiagonalBRTVLiteralKoszulModule31

/-! The actual bounded two-term Koszul object belongs to the class of
finite projective ambient complexes in BRTV Construction 2.52. This
checks the premise on its real terms, not merely on a quasi-isomorphic
complex or its coker. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita BoundedCoh
open SYStalk.StalkBounded
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem literalKoszulTerm_finite_projective31 (Q : Z2.Label F) (i : ℤ) :
    Module.Finite (P k I) ((literalKoszulComplex31 Q).cochain.X i) ∧
      Module.Projective (P k I) ((literalKoszulComplex31 Q).cochain.X i) := by
  by_cases hz : i = 0
  · subst i
    letI := Q.down.finite 0
    letI := Q.down.free 0
    let e := literalKoszulZero31 Q
    exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
      Module.Projective.of_split e.toLinearMap e.symm.toLinearMap (LinearMap.ext e.symm_apply_apply)⟩
  · by_cases hm : i = (-1)
    · subst i
      letI := Q.down.finite (-1)
      letI := Q.down.free (-1)
      let e := literalKoszulMinusOne31 Q
      exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
        Module.Projective.of_split e.toLinearMap e.symm.toLinearMap (LinearMap.ext e.symm_apply_apply)⟩
    · letI : Subsingleton ((literalKoszulComplex31 Q).cochain.X i) :=
        ordinaryStalkCone31_outside (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q) Q.down.d₁ i hm hz
      let b : P k I →ₗ[P k I] (literalKoszulComplex31 Q).cochain.X i := 0
      let a : (literalKoszulComplex31 Q).cochain.X i →ₗ[P k I] P k I := 0
      exact ⟨Module.Finite.of_surjective b (fun z => ⟨0,Subsingleton.elim _ _⟩),
        Module.Projective.of_split a b (LinearMap.ext fun z => Subsingleton.elim _ _)⟩

#print axioms literalKoszulTerm_finite_projective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
