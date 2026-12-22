import HROriginalKMOriginalNoetherianStalk
import HigherReconstruction.D5GeoStalk

/-! Explicit stage-one external input boundary:
Stacks Project, Lemma 10.97.6, tag 0316.
The actual original stalk is already proved Noetherian in this project,
and its precise completion is already identified with the actual R_c.
This wrapper introduces no axiom and does not assume R_c Noetherian. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMCompletedNoetherianInput
open HROriginalKMOriginalNoetherianStalk
universe u

def AdicCompletionNoetherian0316 : Prop :=
  ∀ (R : Type u) [CommRing R] (I : Ideal R),
    IsNoetherianRing R → IsNoetherianRing (AdicCompletion I R)

theorem actualD5CompletedTarget_noetherian_of_tag0316
    {K : Type u} [Field K] [CharZero K] (c : K)
    (tag0316 : AdicCompletionNoetherian0316.{u}) :
    IsNoetherianRing (Local.BaseRing c) := by
  letI : IsNoetherianRing (AdicCompletion (atOrigin c) (Stalk c)) :=
    tag0316 (Stalk c) (atOrigin c) (actualD5ClosedStalk_noetherian c)
  exact isNoetherianRing_of_surjective (AdicCompletion (atOrigin c) (Stalk c))
    (Local.BaseRing c) (stalkCompletion c).toRingEquiv.toRingHom (stalkCompletion c).surjective

#print axioms actualD5CompletedTarget_noetherian_of_tag0316
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMCompletedNoetherianInput
end
