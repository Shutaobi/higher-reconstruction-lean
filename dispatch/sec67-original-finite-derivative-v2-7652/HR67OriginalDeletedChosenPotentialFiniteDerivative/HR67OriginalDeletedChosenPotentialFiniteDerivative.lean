import HigherReconstruction.GRSeries
import HigherReconstruction.GRSingleton
import HigherReconstruction.MoserJetDerivativeCut

/-! The actual relabelled potential of the same deleted model, and the
one-extra-length input for its finite cyclic derivative. No equation
identifying this derivative with a transported differential is used. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Relabel
open CompletedQuotient CompletedGinzburg Moser Moser.InverseLimit
open scoped Classical
variable {k J K : Type} [Field k] {q : GradedQuiver (Option Unit) J}
  (L : Relabel q none (bouquet K)) {W : Series k J}

def originalDeletedChosenPotentialWordSeries (h : Normal q W) : WordSeries k K :=
  ⟨L.potential h, HigherReconstruction.PCDual.GZ.graded (bouquet K) (L.potential h) (L.normal h)⟩

theorem originalDeletedChosenPotential_derivCoeff (h : Normal q W)
    (a : K) (n : ℕ) (w : List K) :
    deriv k a (L.potential h n) w = deriv k (L.a a) (W n) (w.map L.a) := by
  calc
    _ = copy k L.a (deriv k a (L.potential h n)) (w.map L.a) :=
      (copy_value L.ainj (deriv k a (L.potential h n)) w).symm
    _ = deriv k (L.a a) (HigherReconstruction.PCDual.GZ.cut q none W n) (w.map L.a) :=
      congrArg (fun V : Poly k J => V (w.map L.a)) (L.push_deriv h a n)
    _ = _ := by
      have hcut :
          HigherReconstruction.PCDual.GZ.cut q none W n =
            eraseBad (survives q none) k (W n) := by
        apply Finsupp.ext
        intro u
        by_cases hu : Good (survives q none) u
        · simp only [Reduced.coeff, erase_value, if_pos hu]
        · simp only [Reduced.coeff, erase_value, if_neg hu]
      have hkeep : Good (survives q none) (w.map L.a) :=
        (L.lifts_word (w.map L.a)).mpr ⟨w,rfl⟩
      rw [hcut, ← erase_deriv (survives q none) (L.arrow a) (W n), erase_value, if_pos hkeep]

theorem originalDeletedChosenPotential_finiteDerivCoeff (h : Normal q W)
    (a : K) (N : ℕ) (i : Fin (N+1)) (w : List K) :
    (polyJet (N+1) (deriv k a
      (flatten (trunc (N+2) (originalDeletedChosenPotentialWordSeries L h))))).val i w =
      deriv k (L.a a) (W (i.val+1)) (w.map L.a) := by
  have he :=
    polyJet_deriv_flat a (originalDeletedChosenPotentialWordSeries L h) (N+1)
  exact (congrArg (fun Q : WordJet k K (N+1) => Q.val i w) he).trans
    (originalDeletedChosenPotential_derivCoeff L h a (i.val+1) w)

#print axioms originalDeletedChosenPotential_derivCoeff
#print axioms originalDeletedChosenPotential_finiteDerivCoeff
end HigherReconstruction.PCDual.GZ.Relabel
end
