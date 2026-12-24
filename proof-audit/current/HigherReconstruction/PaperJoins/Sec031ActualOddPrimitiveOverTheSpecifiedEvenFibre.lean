import HigherReconstruction.OddRoofTailQuasi

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
open Characteristic
open Twist (Fn boundary)

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

/-- Normalize the existing linear contraction, not the original graph map.
The result has literal restriction zero in the actual even complex. -/
def normalizedOddH31 (p : ℤ) : Module.End k (Arrays P) :=
  totalH P p - (back P (p-1)).comp ((restrict P).comp (totalH P p))

/-- Use named linear-map application rules, avoiding the expensive conversion
of the entire dependent tail or differential expression under change. -/
theorem normalizedOddH_eval31 (p : ℤ) (f : Arrays P) :
    normalizedOddH31 P p f = totalH P p f - back P (p-1) (restrict P (totalH P p f)) := by
  simp only [normalizedOddH31, LinearMap.sub_apply, LinearMap.comp_apply]

private theorem normalizedOddH_tail31 {M s p : ℤ} {f : Arrays P}
    (hf : f ∈ tail P .odd M s p) :
    normalizedOddH31 P p f ∈ tail P .odd M s (p-1) := by
  have hh := tail_totalH P hf
  have hr := (projection_every_tail P M s).preserves hh
  rw [normalizedOddH_eval31]
  exact (tail P .odd M s (p-1)).sub_mem hh (tail_include P (tail_back P hr))

theorem normalizedOddH_restrict31 {p : ℤ} {f : Arrays P}
    (hf : f ∈ oddC P p) : restrict P (normalizedOddH31 P p f) = 0 := by
  have hr := rest_mem P (totalH_mem P hf)
  rw [normalizedOddH_eval31]
  rw [map_sub, back_section P hr, sub_self]

theorem normalizedOddH_boundary31 {p : ℤ} {f : Arrays P}
    (hf : f ∈ oddC P p) (hz : δ (d P) p f = 0) :
    δ (d P) (p-1) (normalizedOddH31 P p f) = f - back P p (restrict P f) := by
  have hh := total_homotopy P hf
  rw [hz, map_zero, add_zero] at hh
  have hr := rest_mem P (totalH_mem P hf)
  have rclosed : δ (dg₀ P) (p-1) (restrict P (totalH P p f)) = 0 := by
    rw [← restrict_δ P (p-1) (totalH P p f), hh, map_sub,
      back_section P (rest_mem P hf), sub_self]
  rw [normalizedOddH_eval31]
  rw [map_sub, hh, back_chain P hr, rclosed, map_zero, sub_zero]

/-- Lift a specified even primitive of the literal restriction, *in the
specified restriction fibre*. This strengthens projection_every_tail.inj,
which gives only an unspecified primitive. Still a linear cochain result;
it does not replace a Taylor cochain or assert an MC lift. -/
theorem oddPrimitiveInGivenFibre31 {M s p : ℤ} {f t : Arrays P}
    (hf : f ∈ tail P .odd M s p) (hz : δ (d P) p f = 0)
    (ht : t ∈ tail P .even M s (p-1))
    (he : δ (dg₀ P) (p-1) t = restrict P f) :
    let h := normalizedOddH31 P p f + back P (p-1) t
    h ∈ tail P .odd M s (p-1) ∧ restrict P h = t ∧ δ (d P) (p-1) h = f := by
  dsimp only
  refine ⟨(tail P .odd M s (p-1)).add_mem (normalizedOddH_tail31 P hf)
    (tail_include P (tail_back P ht)), ?_, ?_⟩
  · rw [map_add, normalizedOddH_restrict31 P hf.1, back_section P ht.1, zero_add]
  · rw [map_add, normalizedOddH_boundary31 P hf.1 hz, back_chain P ht.1,
      sub_add_cancel, he, sub_add_cancel]

#print axioms normalizedOddH_restrict31
#print axioms normalizedOddH_boundary31
#print axioms oddPrimitiveInGivenFibre31
end HigherReconstruction.OddRoof.Taylor.Prism
end
