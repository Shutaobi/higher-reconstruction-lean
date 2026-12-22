import HigherReconstruction.GZAdicFinite
import Mathlib.RingTheory.Artinian.Ring
noncomputable section
namespace HigherReconstruction.PCDual.GZ.AdicRadical
universe u
variable (k : Type u) [Field k]

theorem artin : ArtinNilpotence k := by
  intro B _ _ _
  letI : IsArtinian B B := isArtinian_of_tower k (inferInstance : IsArtinian k B)
  obtain ⟨n,h⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R:=B)
  refine ⟨n,?_⟩
  simpa only [radical,TwoSidedIdeal.asIdeal_jacobson,TwoSidedIdeal.bot_asIdeal] using h

#print axioms artin
end HigherReconstruction.PCDual.GZ.AdicRadical

