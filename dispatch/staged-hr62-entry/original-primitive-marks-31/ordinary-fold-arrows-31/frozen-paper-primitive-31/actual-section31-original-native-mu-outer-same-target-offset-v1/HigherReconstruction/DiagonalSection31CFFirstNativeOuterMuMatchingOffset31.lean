import HigherReconstruction.DiagonalSection31CFFirstNativeOuterMuCutGradeFilter31
import HigherReconstruction.DiagonalSection31PrintedOddMuOuterWordRead31

/-! A nonzero outer μ₁ cut term with the same fixed native target forces
the inserted symbol to have exactly the target Laurent offset, and
forces a genuine binary outer word. This uses actual product support. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (B : Palette k I)

theorem printedCFFirstNativeOuterMuMatchingOffset31 (o : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) {w l m r : List (B.S × ℤ)}
    (b v : B.S) (t : ℤ) (y : B.S × ℤ) (hc : (l,m,r) ∈ allCuts w)
    (hn : printedCFFirstNativeOuterMuTerm31 B o W d x (l,m,r) b
      (v,2*t+charge true w) y ≠ 0) :
    l.length+r.length = 1 ∧ y.2 = t := by
  have hnonzero : (mu₁ B (l ++ (y.1,2*y.2+charge true m)::r))
      (v,2*t+charge true w) ≠ 0 := by
    intro hz
    apply hn
    simp only [printedCFFirstNativeOuterMuTerm31,hz,mul_zero]
  have htag : printedOddHalfSymbolOutput31 (fun _ => y.1) (fun _ => y.2) m =
      (y.1,2*y.2+charge true m) := by
    change (y.1,charge true m+2*y.2) = (y.1,2*y.2+charge true m)
    rw [add_comm (charge true m)]
  have hproduct : (v,2*t+charge true w) ∈
      (mu₁ B (l ++ printedOddHalfSymbolOutput31 (fun _ => y.1) (fun _ => y.2) m::r)).support := by
    rw [htag]
    exact Finsupp.mem_support_iff.mpr hnonzero
  obtain ⟨hlen,hp⟩ := printedOddOuterMuHalfSlotSupport31 B (fun _ => y.1) (fun _ => y.2) hc hproduct
  refine ⟨hlen,?_⟩
  change 2*t+charge true w = charge true w+2*y.2 at hp
  omega

#print axioms printedCFFirstNativeOuterMuMatchingOffset31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
