import HROriginalKMCechLocalizationNil

/-! Carry the original principal nil ideal through an actual
principal-localization equivalence and its actual read. -/
noncomputable section
namespace HigherReconstruction.HROriginalKMCechLocalizationNil
universe u
variable {A B : Type u} [CommRing A] [CommRing B]

theorem cechAway_nilpotent_mem_span (d n : A) (f : A →+* B)
    (e : Localization.Away d ≃+* B) (hread : ∀ a, e (algebraMap A (Localization.Away d) a) = f a)
    (hgen : ∀ a, IsNilpotent a → a ∈ Ideal.span {n})
    (z : B) (hz : IsNilpotent z) : z ∈ Ideal.span {f n} := by
  obtain ⟨m,a,ha,h⟩ := cechAway_nilpotent_numerator d (e.symm z) (hz.map e.symm.toRingHom)
  obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp (hgen a ha)
  have h' : e (e.symm z * (algebraMap A (Localization.Away d)) d ^ m) =
      e ((algebraMap A (Localization.Away d)) a) := congrArg e h
  rw [e.map_mul,e.map_pow,e.apply_symm_apply,hread,hread,hx,map_mul] at h'
  let I : Ideal B := Ideal.span {f n}
  have hI : z * (f d)^m ∈ I := by
    rw [h']
    exact Ideal.mem_span_singleton.mpr ⟨f x,rfl⟩
  have hd : IsUnit (f d) := by
    rw [← hread]
    exact IsUnit.map e.toRingHom (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d)
  obtain ⟨v,hv⟩ := hd.pow m
  rw [← hv] at hI
  have hmul := I.mul_mem_left (↑v⁻¹ : B) hI
  have he : (↑v⁻¹ : B) * (z * ↑v) = z := by
    calc
      _ = z * ((↑v⁻¹ : B)*↑v) := by ring
      _ = z := by simp
  rwa [he] at hmul

#print axioms cechAway_nilpotent_mem_span
end HigherReconstruction.HROriginalKMCechLocalizationNil
