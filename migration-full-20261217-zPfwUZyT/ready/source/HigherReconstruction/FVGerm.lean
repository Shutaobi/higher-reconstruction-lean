import HigherReconstruction.FUStrict
import HigherReconstruction.FLParameter
import HigherReconstruction.FTAction

/-!
# Noetherianity, locality and finite-module completeness at the actual germ
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 1600000
universe u
variable {K : Type u} [Field K] {c : K}


theorem noeth (c : K) : IsNoetherianRing (Local.BaseRing c) := by
  letI := Height.ambient_noetherian K
  exact isNoetherianRing_of_surjective _ _ (Ideal.Quotient.mk (Local.equation c))
    Ideal.Quotient.mk_surjective

variable [CharZero K]

theorem local_ring (c : K) : IsLocalRing (Local.BaseRing c) := by
  letI := (residue c).domain_nontrivial
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (Local.equation c))
    Ideal.Quotient.mk_surjective

theorem germ (c : K) (M : Type u) [AddCommGroup M] [Module (Local.BaseRing c) M]
    [Module.Finite (Local.BaseRing c) M] :
    IsAdicComplete (maximal c) M := by
  letI := noeth c
  letI := local_ring c
  letI := complete_germ c
  exact complete_finite M _ (germ_maximal c).ne_top

#print axioms germ
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

