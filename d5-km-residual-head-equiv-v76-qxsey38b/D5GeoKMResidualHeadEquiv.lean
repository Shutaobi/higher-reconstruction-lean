import D5GeoKMResidualHeadEvalOnly

/-! Complete the actual C₁ head-chart localization equivalence using the
strictly checked evaluation of the same quotient and the same fixed old chart.
There is no independent graph model, global coverage, or tilting choice. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
open Polynomial (C X)
universe u

section Actual
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z^2 = -1})

def actual_head_eval_hom : Head c i →+* VPrincipal c i :=
  Ideal.Quotient.lift (headIdeal c i)
    (Polynomial.eval₂RingHom (inVPrincipal c i) (headWOnV c i))
    (fun _ h => RingHom.mem_ker.mp (actual_head_eval_kills_checked c i h))

private theorem evalHom_scalar (a : VChart c i) :
    actual_head_eval_hom c i (headScalar c i a) = inVPrincipal c i a := by
  simp only [actual_head_eval_hom, headScalar, RingHom.comp_apply, headMk,
    Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

private theorem evalHom_w : actual_head_eval_hom c i (headW c i) = headWOnV c i := by
  simp only [actual_head_eval_hom, headW, headMk, Ideal.Quotient.lift_mk,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem head_chart_relation :
    headScalar c i (headYPrime c i) = headW c i * headScalar c i (headTailQ c i) := by
  apply sub_eq_zero.mp
  change headMk c i (C (headYPrime c i)) - headMk c i X *
    headMk c i (C (headTailQ c i)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem point_unit_on_v : IsUnit (actual_head_eval_hom c i (headPvImage c i)) := by
  rw [headPvImage, evalHom_scalar]
  exact isUnit_of_mul_eq_one _ _ (IsLocalization.Away.mul_invSelf
    (S := VPrincipal c i) (headPv c i))

private theorem point_unit_on_head :
    IsUnit (vScalarInHeadPrincipal c i (headPv c i)) :=
  isUnit_of_mul_eq_one _ _ (IsLocalization.Away.mul_invSelf
    (S := HeadPrincipal c i) (headPvImage c i))

private def forward : HeadPrincipal c i →+* VPrincipal c i :=
  IsLocalization.Away.lift (S := HeadPrincipal c i) (g := actual_head_eval_hom c i)
    (headPvImage c i) (point_unit_on_v c i)

private def backward : VPrincipal c i →+* HeadPrincipal c i :=
  IsLocalization.Away.lift (S := VPrincipal c i) (g := vScalarInHeadPrincipal c i)
    (headPv c i) (point_unit_on_head c i)

private theorem forward_scalar (a : VChart c i) :
    forward c i (inHeadPrincipal c i (headScalar c i a)) = inVPrincipal c i a :=
  (IsLocalization.Away.lift_eq (S := HeadPrincipal c i) (g := actual_head_eval_hom c i)
    (headPvImage c i) (point_unit_on_v c i) (headScalar c i a)).trans
      (evalHom_scalar c i a)

private theorem forward_w : forward c i (inHeadPrincipal c i (headW c i)) = headWOnV c i :=
  (IsLocalization.Away.lift_eq (S := HeadPrincipal c i) (g := actual_head_eval_hom c i)
    (headPvImage c i) (point_unit_on_v c i) (headW c i)).trans (evalHom_w c i)

private theorem backward_scalar (a : VChart c i) :
    backward c i (inVPrincipal c i a) = vScalarInHeadPrincipal c i a :=
  IsLocalization.Away.lift_eq (S := VPrincipal c i) (g := vScalarInHeadPrincipal c i)
    (headPv c i) (point_unit_on_head c i) a

private theorem backward_w : backward c i (headWOnV c i) = inHeadPrincipal c i (headW c i) := by
  have h := congrArg (backward c i) (head_tail_unit c i)
  simp only [map_mul, map_one, backward_scalar] at h
  have y := congrArg (inHeadPrincipal c i) (head_chart_relation c i)
  change vScalarInHeadPrincipal c i (headYPrime c i) =
    inHeadPrincipal c i (headW c i * headScalar c i (headTailQ c i)) at y
  rw [map_mul] at y
  change vScalarInHeadPrincipal c i (headYPrime c i) =
    inHeadPrincipal c i (headW c i) * vScalarInHeadPrincipal c i (headTailQ c i) at y
  rw [headWOnV, map_mul, backward_scalar, y, mul_assoc, h, mul_one]

private theorem head_forward_backward :
    (backward c i).comp (forward c i) = RingHom.id (HeadPrincipal c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (headPvImage c i))
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change backward c i (forward c i (inHeadPrincipal c i (headScalar c i a))) =
      inHeadPrincipal c i (headScalar c i a)
    simp only [forward_scalar, backward_scalar, vScalarInHeadPrincipal, RingHom.comp_apply]
  · change backward c i (forward c i (inHeadPrincipal c i (headW c i))) =
      inHeadPrincipal c i (headW c i)
    rw [forward_w, backward_w]

private theorem head_backward_forward :
    (forward c i).comp (backward c i) = RingHom.id (VPrincipal c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (headPv c i))
  apply RingHom.ext
  intro a
  change forward c i (backward c i (inVPrincipal c i a)) = inVPrincipal c i a
  rw [backward_scalar]
  exact forward_scalar c i a

def actual_residual_head_localization : HeadPrincipal c i ≃+* VPrincipal c i :=
  RingEquiv.ofHomInv (forward c i) (backward c i)
    (head_forward_backward c i) (head_backward_forward c i)

theorem head_localization_old_scalar (a : VChart c i) :
    actual_residual_head_localization c i (vScalarInHeadPrincipal c i a) =
      inVPrincipal c i a :=
  forward_scalar c i a

theorem head_localization_actual_w :
    actual_residual_head_localization c i (inHeadPrincipal c i (headW c i)) =
      headWOnV c i :=
  forward_w c i


theorem head_localization_inverse_old_scalar (a : VChart c i) :
    (actual_residual_head_localization c i).symm (inVPrincipal c i a) =
      vScalarInHeadPrincipal c i a :=
  backward_scalar c i a

end Actual

#print axioms actual_head_eval_hom
#print axioms actual_residual_head_localization
#print axioms head_localization_old_scalar
#print axioms head_localization_actual_w
#print axioms head_localization_inverse_old_scalar

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
