import HigherReconstruction.DiagonalSection31CFFirstNativeOuterMuMatchingOffset31

/-! At the same fixed native output as the inner μ₁ sum, the outer sum in
one exterior sector uses at most the one Laurent offset of that output.
If the matching column is absent from the original support its actual
polynomial value is zero, so there is no exceptional cut. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open scoped Classical BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (B : Palette k I)

theorem printedCFFirstNativeOuterMuSingleOffsetSum31 (o : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) (w : List (B.S × ℤ))
    (b v : B.S) (t : ℤ) :
    ((allCuts w).map fun c =>
      ∑ y ∈ (printedCFFirstActualCutColumn31 B o W d x c.2.1 b).support.filter
        (fun y => y.1=b),
          printedCFFirstNativeOuterMuTerm31 B o W d x c b (v,2*t+charge true w) y).sum =
    ((allCuts w).map fun c =>
      printedCFFirstNativeOuterMuTerm31 B o W d x c b (v,2*t+charge true w) (b,t)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,m,r⟩ hc
  apply Finset.sum_eq_single (b,t)
  · intro y hy hne
    by_contra hnonzero
    have hy₁ : y.1=b := (Finset.mem_filter.mp hy).2
    have hy₂ : y.2=t :=
      (printedCFFirstNativeOuterMuMatchingOffset31 B o W d x b v t y hc hnonzero).2
    exact hne (Prod.ext hy₁ hy₂)
  · intro hmissing
    have hz : printedCFFirstActualCutColumn31 B o W d x m b (b,t) = 0 :=
      Finsupp.not_mem_support_iff.mp (fun h => hmissing (Finset.mem_filter.mpr ⟨h,rfl⟩))
    simp only [printedCFFirstNativeOuterMuTerm31,hz,map_zero,mul_zero,zero_mul]

#print axioms printedCFFirstNativeOuterMuSingleOffsetSum31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
