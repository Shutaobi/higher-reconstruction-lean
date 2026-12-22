import HigherReconstruction.DiagonalSection31DROriginalOmegaOneDualCoordinate31

/-! On the same Ω₁ quotient, readback of the old even wire and its
dt₀ copy. These identities detect both input polynomials and do not assume
that every form is in the image. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
variable {k : Type} [Field k]

theorem dualRead_poly31 (p : Polynomial k) :
    dualRead31 k (poly31 k p) = TrivSqZeroExt.inl p := by
  let i : Polynomial k →ₐ[k] DualLine31 k := IsScalarTower.toAlgHom k _ _
  have hi (a : Polynomial k) : i a = TrivSqZeroExt.inl a := by
    change algebraMap (Polynomial k) (DualLine31 k) a = TrivSqZeroExt.inl a
    rw [TrivSqZeroExt.algebraMap_eq_inl]
  have h : (dualRead31 k).comp (poly31 k) = i := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, show poly31 k Polynomial.X = time31 k from Polynomial.aeval_X _,
      dualRead_time31, hi]
  exact (DFunLike.congr_fun h p).trans (hi p)

theorem dualRead_dpoly31 (p : Polynomial k) :
    dualRead31 k (dpoly31 k p) = TrivSqZeroExt.inr p := by
  change dualRead31 k (poly31 k p * dtime31 k) = TrivSqZeroExt.inr p
  rw [map_mul, dualRead_poly31, dualRead_dtime31, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]

theorem dpoly_injective31 (k : Type) [Field k] : Function.Injective (dpoly31 k) := by
  intro p q h
  have e := congrArg (dualRead31 k) h
  rw [dualRead_dpoly31, dualRead_dpoly31] at e
  exact congrArg TrivSqZeroExt.snd e

theorem poly_injective31 (k : Type) [Field k] : Function.Injective (poly31 k) := by
  intro p q h
  have e := congrArg (dualRead31 k) h
  rw [dualRead_poly31, dualRead_poly31] at e
  exact congrArg TrivSqZeroExt.fst e

#print axioms dualRead_poly31
#print axioms dualRead_dpoly31
#print axioms dpoly_injective31
#print axioms poly_injective31
end HigherReconstruction.HRForms.Line
end
