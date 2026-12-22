import Mathlib.RingTheory.Ideal.Operations

/-! Two principal divisors meet scheme-theoretically without a
repeated component if the first is prime and does not contain the
second generator. This does not require comaximality or a UFD. -/
namespace HigherReconstruction.HROriginalKMPrimeDivisorIntersection
universe u
variable {R : Type u} [CommRing R] {a b : R}

theorem principalPrimeDivisor_inter (ha : (Ideal.span {a}).IsPrime) (hb : b ∉ Ideal.span {a}) :
    Ideal.span {a*b} = Ideal.span {a} ⊓ Ideal.span {b} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨Ideal.mem_span_singleton.mpr ⟨b,rfl⟩, Ideal.mem_span_singleton.mpr ⟨a,mul_comm _ _⟩⟩
  · intro z hz
    have hu : z ∈ Ideal.span {a} := hz.1
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hz.2
    rw [ht] at hu
    obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp ((ha.mem_or_mem hu).resolve_left hb)
    exact Ideal.mem_span_singleton.mpr ⟨s, by rw [ht, hs, ← mul_assoc, mul_comm b a]⟩

theorem principalPrimeDivisor_radical (ha : (Ideal.span {a}).IsPrime) (hb : b ∉ Ideal.span {a})
    (hr : (Ideal.span {b}).IsRadical) : (Ideal.span {a*b}).IsRadical := by
  rw [principalPrimeDivisor_inter ha hb]
  exact ha.isRadical.inf hr

#print axioms principalPrimeDivisor_inter
#print axioms principalPrimeDivisor_radical
end HigherReconstruction.HROriginalKMPrimeDivisorIntersection
