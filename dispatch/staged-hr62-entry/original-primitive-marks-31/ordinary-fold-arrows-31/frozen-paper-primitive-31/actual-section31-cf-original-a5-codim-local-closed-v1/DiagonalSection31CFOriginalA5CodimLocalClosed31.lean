import HigherReconstruction.DiagonalSection31CFOriginalA5CodimPotentialMap31
import HigherReconstruction.DiagonalSection31CFOriginalA5PotentialExteriorClosed31
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The exact ordered local A.5 form is closed at the actual patch
center. The standard real C² Schwarz symmetry is applied to the very
same native potential f, not given as a named CF hypothesis. This
does not identify all compactified faces or prove Stokes. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Filter Topology FaceCensus

variable {b n : ℕ} {G : Codim b n}

theorem cf31OriginalA5CodimLocalClosed31
    (O E : Set (Chart ℝ b n)) (hO : IsOpen O)
    (x : Chart ℝ b n) (hx : x ∈ O) (hE : x ∈ E)
    (Θ : ↥G.arcs → Chart ℝ b n → ℝ × ℝ)
    (hΘ : ∀ e, ContDiffOn ℝ 2 (Θ e) O)
    (unit : ∀ (e : ↥G.arcs) (y : E), radius (Θ e y.val) = 1)
    (arcs : Fin G.arcs.card ≃ ↥G.arcs) :
    ∃ (V : Set (Chart ℝ b n)) (f : Chart ℝ b n → Fin G.arcs.card → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ ContDiffAt ℝ 2 f x ∧
      (∀ (y : E) (_ : y.val ∈ V) (v : Fin G.arcs.card → Chart ℝ b n),
        (Matrix.of fun (j i : Fin G.arcs.card) => fderiv ℝ f y.val (v j) i).det =
          (Matrix.of fun (j i : Fin G.arcs.card) => cf31CircleForm (Θ (arcs i) y.val)
            (fderiv ℝ (Θ (arcs i)) y.val (v j)) / (2*Real.pi)).det) ∧
      ∀ v : Fin (G.arcs.card+1) → Chart ℝ b n,
        (∑ r : Fin (G.arcs.card+1), (-1 : ℝ)^r.val *
          fderiv ℝ (fun y => (Matrix.of (fun (a j : Fin G.arcs.card) =>
            fderiv ℝ f y (v (r.succAbove a)) j)).det) x (v r)) = 0 := by
  obtain ⟨V,f,hV,hxV,hVO,hf,read⟩ :=
    cf31A5OriginalCodimLocalOrderedPotentialMap31 O E hO x hx hE Θ hΘ unit arcs
  refine ⟨V,f,hV,hxV,hVO,hf,read,?_⟩
  intro v
  exact cf31OriginalA5PotentialExteriorDerivative_zero_of_symm31 f x hf
    (hf.isSymmSndFDerivAt (by simp)) v

#print axioms cf31OriginalA5CodimLocalClosed31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
