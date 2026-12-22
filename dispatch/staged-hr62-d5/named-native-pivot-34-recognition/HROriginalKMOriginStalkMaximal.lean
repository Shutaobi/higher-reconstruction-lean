import HigherReconstruction.D5GeoStalk

/-! The very ideal used by the verified affine stalk completion is
maximal, by the actual completed residue and the verified first jet.
No projective scheme or excellence result is needed for this statement. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine

universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

theorem actualOriginStalk_residue_kernel :
    atOrigin c = RingHom.ker ((residue c).comp (stalkMap c)) := by
  ext a
  have h := (stalk_recognized c).strict 1 a
  rw [pow_one, pow_one, residue_max, RingHom.mem_ker] at h
  exact h.symm

theorem actualOriginStalk_residue_surjective :
    Function.Surjective ((residue c).comp (stalkMap c)) := by
  intro k
  obtain ⟨a, h⟩ := residue_surjective c k
  refine ⟨algebraMap (Surface c) (Stalk c) a, ?_⟩
  change residue c (stalkMap c (algebraMap (Surface c) (Stalk c) a)) = k
  rw [stalkMap_apply]
  exact h

theorem actualOriginStalk_completionIdeal_isMaximal : (atOrigin c).IsMaximal := by
  rw [actualOriginStalk_residue_kernel]
  exact RingHom.ker_isMaximal_of_surjective _ (actualOriginStalk_residue_surjective c)

#print axioms actualOriginStalk_residue_kernel
#print axioms actualOriginStalk_completionIdeal_isMaximal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine
