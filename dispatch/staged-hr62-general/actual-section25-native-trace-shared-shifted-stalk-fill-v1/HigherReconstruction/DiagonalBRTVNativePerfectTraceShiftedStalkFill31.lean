import HigherReconstruction.DiagonalBRTVNativePerfectConeTrace31
import HigherReconstruction.DiagonalBRTVNativePerfectConeShiftedStalkFill31

/-! One integer bound serves the finite original trace, uniformly in
the coherent stalk and its shift. Each derived fill uses that very same
target, so the witnesses compose in qAc without moving the stalk again. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

theorem actualNativePerfectConeTrace_shiftedStalkPostHits31
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
    {A B : BoundedCoh R} {f : A ⟶ B} (trace : NativePerfectConeTrace31 R f) :
    ∃ bound : ℤ, NativeQAcShiftedStalkPostHits31 f bound := by
  induction trace with
  | nil A =>
      refine ⟨0, ?_⟩
      intro C r _ c
      refine ⟨c, ?_⟩
      change (qAc R).map (𝟙 A) ≫ c = c
      rw [CategoryTheory.Functor.map_id (qAc R), Category.id_comp]
  | cons s t hs _ ih =>
      obtain ⟨ℓ,hℓ⟩ := actualNativePerfectCone_shiftedStalkPostHits31 hLift s hs
      obtain ⟨m,hm⟩ := ih
      refine ⟨min ℓ m, ?_⟩
      intro C r hr c
      obtain ⟨d,hd⟩ := hℓ C r (lt_of_lt_of_le hr (min_le_left ℓ m)) c
      obtain ⟨e,he⟩ := hm C r (lt_of_lt_of_le hr (min_le_right ℓ m)) d
      change (qAc R).map s ≫ d = c at hd
      change (qAc R).map t ≫ e = d at he
      refine ⟨e, ?_⟩
      change (qAc R).map (s ≫ t) ≫ e = c
      rw [CategoryTheory.Functor.map_comp, Category.assoc, he, hd]

#print axioms actualNativePerfectConeTrace_shiftedStalkPostHits31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
