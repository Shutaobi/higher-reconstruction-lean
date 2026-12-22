import HigherReconstruction.DiagonalExteriorPeak
import HigherReconstruction.DiagonalPairFrame
import HigherReconstruction.DiagonalMixedCAR
import HigherReconstruction.DiagonalRightShift

/-!
# Top y-column, vacuum z-row: Y → (S/I)[−n]

The map is graded of degree zero *with this shift*. Both creation
terms die for exterior reasons, and both contraction terms die in the
actual ideal quotient. Thus the map is a natural map of right dg modules.
-/

namespace HigherReconstruction.DiagonalPoint
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal DiagonalWeights DiagonalMixed DiagonalCurved
open DiagonalExterior DiagonalRect DiagonalResidue ExteriorFiniteBasis
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
    {F : MvPowerSeries I (Periodic k)} {b : I → MvPowerSeries I (Periodic k)}
    (hb : Splits F b)
open KoszulExteriorCone DiagonalRight

def read : End (Coeff k I) I →ₗ[S k I] Bar k I := test (pairFrame hb) (corner I)

theorem read_apply (f : End (Coeff k I) I) :
    read hb f = modI k I (aug (f (omegaForm (S k I) I))) := by
  rw [read,corner,pair_test,floorIdx,aug_coord]
  rfl

theorem read_create [DecidableEq I] (i : I ⊕ I) (f : End (Coeff k I) I) :
    read hb (create i f) = 0 := by
  rw [read_apply]
  cases i with
  | inl i =>
    rw [create,left_apply,Module.End.mul_apply,wedge_apply,map_mul,aug_ι,zero_mul,map_zero]
  | inr i =>
    rw [create,right_apply,Module.End.mul_apply,wedge_apply,omega_left,map_zero,map_zero,map_zero]

#print axioms read_apply
#print axioms read_create
end
end HigherReconstruction.DiagonalPoint
