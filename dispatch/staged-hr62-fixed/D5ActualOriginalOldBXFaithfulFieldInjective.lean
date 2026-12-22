import HROriginalKMOldGenericBXToFaithfulField

/-! Faithfulness of the already displayed second localization
read. Clear the literal Xprime denominator after the genuine
old D(B) map; the original RingHom is not replaced. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {F : Type u} [Field F] (f : HROriginalWireBase.Surface K →+* F) (hf : Function.Injective f)

theorem originalOldWireBXToFaithfulField_injective :
    Function.Injective (originalOldWireBXToFaithfulField K f hf) := by
  intro x y hxy
  let g := originalOldWireBXToFaithfulField K f hf
  let a₀ := originalOldWireBXDen K
  change g x = g y at hxy
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := OriginalOldWireBX K) a₀ (x - y)
  have h := congrArg g ha
  change g ((x - y) * (algebraMap (OriginalOldWireB K) (OriginalOldWireBX K) a₀) ^ n) =
    g (algebraMap (OriginalOldWireB K) (OriginalOldWireBX K) a) at h
  rw [map_mul, map_sub, hxy, sub_self, zero_mul] at h
  change 0 = originalOldWireBXToFaithfulField K f hf
    (algebraMap (OriginalOldWireB K) (OriginalOldWireBX K) a) at h
  rw [originalOldWireBXToFaithfulField_base] at h
  have ha₀ : a = 0 := originalOldWireBToFaithfulField_injective K f hf
    (h.symm.trans ((originalOldWireBToFaithfulField K f hf).map_zero).symm)
  rw [ha₀, map_zero] at ha
  have hu := IsLocalization.Away.algebraMap_pow_isUnit (S := OriginalOldWireBX K) a₀ n
  exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp ha)

#print axioms originalOldWireBXToFaithfulField_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
