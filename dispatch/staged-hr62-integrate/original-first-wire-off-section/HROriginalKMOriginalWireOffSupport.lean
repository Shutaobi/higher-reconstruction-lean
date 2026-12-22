import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.Tactic.Ring

/-!
The original paired-root wire has two literal section coordinates.
At an arbitrary prime, simultaneous vanishing of its four first-wire
coefficients forces both coordinates to vanish. The only cancellation
away from this branch is in a prime ideal, not a field-valued point.
-/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalWireOffSupport
variable {R : Type*} [CommRing R]

theorem prime_avoids_unit (P : PrimeSpectrum R) {a : R} (h : IsUnit a) : a ∉ P.asIdeal := by
  rintro ha
  obtain ⟨u, rfl⟩ := h
  apply P.isPrime.one_notMem
  simpa using P.asIdeal.mul_mem_left (↑u⁻¹ : R) ha

theorem pairedRoot_positive_factor (a b f : R) :
    (a + b + f) * (a * b + a * f + b * f) - a * b * f =
      (a + b) * (b + f) * (f + a) := by ring

theorem pairedRoot_wire_zero_support (P : PrimeSpectrum R)
    (X Y Z ρ a b f τ u₁ u₃ u₄ u₅ O Q : R)
    (hρ : ρ = τ * u₁) (ha : a = τ * u₃) (hb : b = τ * u₄) (hf : f = τ * u₅)
    (htwo : IsUnit (2 : R))
    (h₃₄ : IsUnit (u₃ + u₄)) (h₄₅ : IsUnit (u₄ + u₅)) (h₅₃ : IsUnit (u₅ + u₃))
    (hp : O = (Z + ρ ^ 2) * (Z - (a * b + a * f + b * f)))
    (hs : Q = (a + b + f) * (Z + ρ ^ 2) - a * b * f)
    (hA : X - O ∈ P.asIdeal) (hB : Y - Q ∈ P.asIdeal)
    (hC : X + O ∈ P.asIdeal)
    (hD : Z * (Y + Q) + 2 * (-(ρ ^ 2) * (a * b * f)) ∈ P.asIdeal) :
    Z + ρ ^ 2 ∈ P.asIdeal ∧ Y + a * b * f ∈ P.asIdeal := by
  let M := a + b + f
  let N := a * b + a * f + b * f
  let L := a * b * f
  have hP2 : (2 : R) * ((Z + ρ ^ 2) * (Z - N)) ∈ P.asIdeal := by
    have he : (X + O) - (X - O) = (2 : R) * ((Z + ρ ^ 2) * (Z - N)) := by
      rw [hp]
      change X + (Z + ρ ^ 2) * (Z - N) - (X - (Z + ρ ^ 2) * (Z - N)) = _
      ring
    rw [← he]
    exact P.asIdeal.sub_mem hC hA
  have hP := (P.isPrime.mem_or_mem hP2).resolve_left (prime_avoids_unit P htwo)
  have hD2 : (2 : R) * ((Z + ρ ^ 2) * (M * Z - L)) ∈ P.asIdeal := by
    have he : (Z * (Y + Q) + 2 * (-(ρ ^ 2) * L)) - Z * (Y - Q) =
        (2 : R) * ((Z + ρ ^ 2) * (M * Z - L)) := by
      rw [hs]
      change Z * (Y + (M * (Z + ρ ^ 2) - L)) + 2 * (-(ρ ^ 2) * L) -
        Z * (Y - (M * (Z + ρ ^ 2) - L)) = _
      ring
    rw [← he]
    exact P.asIdeal.sub_mem hD (P.asIdeal.mul_mem_left Z hB)
  have hD' := (P.isPrime.mem_or_mem hD2).resolve_left (prime_avoids_unit P htwo)
  have hz : Z + ρ ^ 2 ∈ P.asIdeal := by
    by_contra hzc
    have hZN := (P.isPrime.mem_or_mem hP).resolve_left hzc
    have hML := (P.isPrime.mem_or_mem hD').resolve_left hzc
    have he : (M * Z - L) - M * (Z - N) = M * N - L := by ring
    have hn : M * N - L ∈ P.asIdeal := by
      rw [← he]
      exact P.asIdeal.sub_mem hML (P.asIdeal.mul_mem_left M hZN)
    change (a + b + f) * (a * b + a * f + b * f) - a * b * f ∈ P.asIdeal at hn
    rw [pairedRoot_positive_factor] at hn
    have e₃₄ : a + b = τ * (u₃ + u₄) := by rw [ha, hb, mul_add]
    have e₄₅ : b + f = τ * (u₄ + u₅) := by rw [hb, hf, mul_add]
    have e₅₃ : f + a = τ * (u₅ + u₃) := by rw [hf, ha, mul_add]
    rw [e₃₄, e₄₅, e₅₃] at hn
    have ht : τ ∈ P.asIdeal := by
      by_contra hc
      rcases P.isPrime.mem_or_mem hn with hp | hp
      · rcases P.isPrime.mem_or_mem hp with hp | hp
        · exact hc ((P.isPrime.mem_or_mem hp).resolve_right (prime_avoids_unit P h₃₄))
        · exact hc ((P.isPrime.mem_or_mem hp).resolve_right (prime_avoids_unit P h₄₅))
      · exact hc ((P.isPrime.mem_or_mem hp).resolve_right (prime_avoids_unit P h₅₃))
    have hρ' : ρ ∈ P.asIdeal := by rw [hρ]; exact P.asIdeal.mul_mem_right u₁ ht
    have ha' : a ∈ P.asIdeal := by rw [ha]; exact P.asIdeal.mul_mem_right u₃ ht
    have hb' : b ∈ P.asIdeal := by rw [hb]; exact P.asIdeal.mul_mem_right u₄ ht
    have hN : N ∈ P.asIdeal :=
      P.asIdeal.add_mem
        (P.asIdeal.add_mem (P.asIdeal.mul_mem_right b ha') (P.asIdeal.mul_mem_right f ha'))
        (P.asIdeal.mul_mem_right f hb')
    have hZ : Z ∈ P.asIdeal := by
      simpa only [sub_add_cancel] using P.asIdeal.add_mem hZN hN
    exact hzc (P.asIdeal.add_mem hZ (by
      rw [pow_two]
      exact P.asIdeal.mul_mem_right ρ hρ'))
  refine ⟨hz, ?_⟩
  have he : (Y - Q) + M * (Z + ρ ^ 2) = Y + a * b * f := by
    rw [hs]
    change Y - (M * (Z + ρ ^ 2) - L) + M * (Z + ρ ^ 2) = Y + L
    ring
  rw [← he]
  exact P.asIdeal.add_mem hB (P.asIdeal.mul_mem_left M hz)

#print axioms prime_avoids_unit
#print axioms pairedRoot_positive_factor
#print axioms pairedRoot_wire_zero_support
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalWireOffSupport
