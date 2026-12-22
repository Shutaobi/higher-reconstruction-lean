import HigherReconstruction.D5GeoRegularPair

/-! Scalar Hartogs with the actual two cleared fractions. Unlike the
endomorphism-module comparison, the source is the ring itself: only
the literal regular-pair divisibility and one cancellation are needed. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.RegularPair
universe u v
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

private theorem powers_mul_injective {a : A} (h : Function.Injective (a * ·)) (n : ℕ) :
    Function.Injective (a ^ n * ·) := by
  induction n with
  | zero => intro x y q; simpa only [pow_zero, one_mul] using q
  | succ n ih =>
    intro x y q
    simp only [pow_succ', mul_assoc] at q
    exact ih (h q)

theorem scalarRingHom_bijective_of_powerClearing {a b : R} (h : RegularPair a b)
    (f : R →+* A) (inj : Function.Injective f) (cancel : Function.Injective (f a * ·))
    (atA : ∀ x : A, ∃ (m : ℕ) (u : R), f u = f (a ^ m) * x)
    (atB : ∀ x : A, ∃ (n : ℕ) (v : R), f v = f (b ^ n) * x) :
    Function.Bijective f := by
  refine ⟨inj, ?_⟩
  intro x
  obtain ⟨m, u, hu⟩ := atA x
  obtain ⟨n, v, hv⟩ := atB x
  have rel : b ^ n * u = a ^ m * v := by
    apply inj
    rw [map_mul, map_mul, hu, hv, mul_left_comm (f (b ^ n))]
  obtain ⟨r, hr⟩ := h.divides m n u ⟨v, rel⟩
  refine ⟨r, powers_mul_injective cancel m ?_⟩
  calc
    _ = f (a ^ m) * f r := congrArg (· * f r) (map_pow f a m).symm
    _ = f (a ^ m * r) := (map_mul f _ _).symm
    _ = f u := congrArg f hr.symm
    _ = f (a ^ m) * x := hu
    _ = _ := congrArg (· * x) (map_pow f a m)

#print axioms scalarRingHom_bijective_of_powerClearing
end HigherReconstruction.D5Contact.Formal.Geometry.RegularPair
