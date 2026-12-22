import HROriginalKMActualCompletedTargetJacobianAxis
import HROriginalKMActualCompletedTargetNormal

/-! The actual prime of the completed target cut out by the reduced
absolute Jacobian has height two. The height flags in the formal
ambient start above the hypersurface equation, so they measure the
height in the target itself. The two-generator upper bound follows
from Stacks 00KQ in the quotient localized at this prime. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
open GenericDoubleRoot Singular Height
open HROriginalKMCompletedNoetherianInput
universe u
variable (K : Type u) [Field K] [CharZero K] (c : K)

theorem actualD5CompletedTargetJacobian_height_two
    (tag0316 : AdicCompletionNoetherian0316.{u}) (tag00KQ : TwoGeneratorBound (S K)) :
    let p := Ideal.comap (actualD5TargetQuotient c) (actualD5TargetAbsoluteJacobian c).radical
    Two (Local.equation c) p ∧ ¬ Three (Local.equation c) p := by
  change Two (Local.equation c) (Ideal.comap (actualD5TargetQuotient c)
    (actualD5TargetAbsoluteJacobian c).radical) ∧
    ¬ Three (Local.equation c) (Ideal.comap (actualD5TargetQuotient c)
      (actualD5TargetAbsoluteJacobian c).radical)
  rw [actualD5TargetAbsoluteJacobian_radical, actualD5TargetAxisRead_kernel_comap]
  exact Local.codimension_two c (originalFormalAmbient_noetherian_of_tag0316 K tag0316) tag00KQ

#print axioms actualD5CompletedTargetJacobian_height_two
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
