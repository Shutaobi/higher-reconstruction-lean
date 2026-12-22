import HigherReconstruction.OddRoofEvaluate

/-! Literal restriction of an entire adic path to its unique even
limit. The proof passes through the same finite partial sums and all
cutoffs, not through one finite word evaluation. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped BigOperators
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I) {M p : ℤ} {a b : ℕ → Arrays P} {f : Arrays P}

theorem actualCFAdicRestrictionReaches31 (h : Reaches P .fixed M p a f)
    (rows : ∀ n, restrict P (a n) = b n) :
    Reaches P .even M p b (restrict P f) := by
  intro m
  obtain ⟨N,hN⟩ := h m
  refine ⟨N,fun n hn => ?_⟩
  have h' := tail_literal P (hN n hn)
  rw [map_sub,map_sum] at h'
  simpa only [rows] using h'

#print axioms actualCFAdicRestrictionReaches31
end HigherReconstruction.OddRoof.Taylor.Prism
