import HigherReconstruction.HR67OriginalDeletedZeroShortWords
import HigherReconstruction.MoserJetAlgebra
import HigherReconstruction.MoserWordSubstitution

/-! The finite quotient of the original surviving degree-zero path
coefficients is read by the usual Moser word truncation, on exactly the
same surviving alphabet and with the same order convention. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Relabel
open CompletedQuotient CompletedGinzburg Literal Jacobi
open Moser.InverseLimit
variable {k J K : Type} [Field k] [Fintype K] {q : GradedQuiver (Option Unit) J}
  (L : Relabel q none (bouquet K))

def originalDeletedMoserWordSeries (x : (gamma q).Miss none → k) : WordSeries k K :=
  asFormal (BouquetModel.readFormal (degreeProjection 0 (L.graded.transport k x)))

theorem originalDeletedMoserWordCoeff (x : (gamma q).Miss none → k) (w : List K) :
    (originalDeletedMoserWordSeries L x).val w.length w =
      x (L.graded.forward (wordPoint w).val) := by
  change c k w (BouquetModel.readFormal (degreeProjection 0 (L.graded.transport k x))) = _
  exact (readFormal_coeff (degreeProjection 0 (L.graded.transport k x)) w).trans
    (L.graded.transport_at x (wordPoint w).val)

theorem originalDeletedMoserJet_eq_iff (N : ℕ) (x y : (gamma q).Miss none → k) :
    trunc (N+1) (originalDeletedMoserWordSeries L x) =
        trunc (N+1) (originalDeletedMoserWordSeries L y) ↔
      ∀ p : OriginalDeletedZeroShort q N, x p.val = y p.val := by
  rw [cut_iff_words]
  constructor
  · intro h p
    obtain ⟨w,rfl⟩ := (originalDeletedZeroShortWord_bijective L N).surjective p
    exact (originalDeletedMoserWordCoeff L x w.val).symm.trans
      ((h w.val (Nat.lt_succ_of_le w.property)).trans (originalDeletedMoserWordCoeff L y w.val))
  · intro h w hw
    rw [originalDeletedMoserWordCoeff L x w, originalDeletedMoserWordCoeff L y w]
    exact h (originalDeletedZeroShortWord L N ⟨w,Nat.le_of_lt_succ hw⟩)

#print axioms originalDeletedMoserWordCoeff
#print axioms originalDeletedMoserJet_eq_iff
end HigherReconstruction.PCDual.GZ.Relabel
end
