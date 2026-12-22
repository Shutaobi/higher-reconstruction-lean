import D5ActualSectionFaceNaturalityV2

/-! A scalar made invertible by the first exact section localization stays
injective after the second one. This discharges the separate survival condition
in the fixed-fixture End face theorem; the genuine section-localization
hypotheses and their commuting readbacks remain explicit. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

variable {R A B C D : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

theorem scalar_injective_after_sectionLocalization
    (S : Submonoid R) (t : B →ₗ[R] D) [IsLocalizedModule S t] (a : R)
    (onSource : Function.Injective (fun y : B => a • y)) :
    Function.Injective (fun z : D => a • z) := by
  have denInj (s : S) : Function.Injective (fun z : D => (s:R) • z) :=
    ((Module.End.isUnit_iff (algebraMap R (Module.End R D) (s:R))).mp
      (IsLocalizedModule.map_units (S:=S) t s)).1
  have zero (z : D) (hz : a • z = 0) : z = 0 := by
    obtain ⟨⟨y,s⟩,hy⟩ := IsLocalizedModule.surj S t z
    change (s:R) • z = t y at hy
    have hyz : t (a • y) = t 0 := by
      rw [map_smul, ← hy, smul_comm a (s:R), hz, smul_zero, map_zero]
    obtain ⟨w,hw⟩ := (IsLocalizedModule.eq_iff_exists S t).mp hyz
    change (w:R) • (a • y) = (w:R) • (0:B) at hw
    have hwB : (w:R) • y = 0 := by
      apply onSource
      simpa only [smul_comm (w:R) a, smul_zero] using hw
    have hwD : (w:R) • t y = 0 := by rw [← map_smul, hwB, map_zero]
    apply denInj s
    change (s:R) • z = (s:R) • (0:D)
    rw [hy, smul_zero]
    exact denInj w (by simpa only [smul_zero] using hwD)
  intro x y hxy
  change a • x = a • y at hxy
  exact sub_eq_zero.mp (zero (x - y) (by rw [smul_sub, hxy, sub_self]))

theorem first_section_denominator_survives
    (P S : Submonoid R) (j : A →ₗ[R] B) (t : B →ₗ[R] D)
    [IsLocalizedModule P j] [IsLocalizedModule S t] (p : P) :
    Function.Injective (fun z : D => (p:R) • z) :=
  scalar_injective_after_sectionLocalization S t (p:R)
    (((Module.End.isUnit_iff (algebraMap R (Module.End R B) (p:R))).mp
      (IsLocalizedModule.map_units (S:=P) j p)).1)

theorem sameFixtureEnd_face_of_localizedSections
    (P S : Submonoid R) (j : A →ₗ[R] B) (t : B →ₗ[R] D)
    [IsLocalizedModule P j] [IsLocalizedModule S t]
    (u : A →ₗ[R] C) (j' : C →ₗ[R] D) (sections : ∀ x, j' (u x) = t (j x))
    (a : Module.End R A) (b : Module.End R B) (c : Module.End R C)
    (left right : Module.End R D)
    (onB : ∀ x, b (j x) = j (a x))
    (onC : ∀ x, c (u x) = u (a x))
    (onLeft : ∀ x, left (j' x) = j' (c x))
    (onRight : ∀ y, right (t y) = t (b y)) :
    left = right :=
  sameFixtureEnd_face_of_sectionSquare P S j t
    (first_section_denominator_survives P S j t) u j' sections a b c left right
    onB onC onLeft onRight

#print axioms scalar_injective_after_sectionLocalization
#print axioms first_section_denominator_survives
#print axioms sameFixtureEnd_face_of_localizedSections

end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
