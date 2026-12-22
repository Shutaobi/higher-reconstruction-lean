import HigherReconstruction.HR67VdBCircularDerivativeCoefficients
import HigherReconstruction.GZLiteralAtoms
import HigherReconstruction.GZPotentialConvention

/-! The negative circular derivative of VdB (10.9) read on the actual
pre-deletion reverse generator. The change to minus the potential does
not change the coefficient differential, mark, or comparison arrow. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Moser
open scoped Classical
universe u
section General
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

/-- Eq. (10.9) for the ordinary original arrows, before deleting anything. -/
def originalNegativeReverseCoeff (W : Series k J) (a : J) (p : (gamma q).Path) : k :=
  if p.start = q.dst a then
    -read original (fun w => vdbCyclicDerivativeCoeff a (W (w.length + 1)) w) p.arrows
  else 0

theorem originalNegativeReverseCoeff_eq (W : Series k J) (a : J) (p : (gamma q).Path) :
    originalNegativeReverseCoeff q W a p = -gradient q W a p := by
  by_cases hp : p.start = q.dst a
  · have hd : (fun w : List J => vdbCyclicDerivativeCoeff a (W (w.length + 1)) w) =
        (fun w : List J => dCyc (fun _ : J => 1) a W w.length w) := by
      funext w
      exact (deriv_coeff_vdbCyclicDerivative a (W (w.length + 1)) w).symm
    rw [originalNegativeReverseCoeff, gradient, if_pos hp, if_pos hp, hd]
  · rw [originalNegativeReverseCoeff, gradient, if_neg hp, if_neg hp, neg_zero]

end General

variable {k J : Type} [Field k] {Q : GradedQuiver (Option Unit) J}
variable (E : CoefficientDifferential (k:=k) (gamma Q))

def originalPCReverse (a : J) : Dual k (Test k (Option Unit) (Letter (Option Unit) J) (gamma Q)) :=
  (E.differential.pathChart (none : Option Unit)).single (Q.dst a) [reverse a]

theorem originalPCReverse_coeff (a : J) :
    chart.values (originalPCReverse E a) = single (q:=Q) (Q.dst a) [reverse a] := by
  change (E.differential.pathChart (none : Option Unit)).values
    ((E.differential.pathChart (none : Option Unit)).single (Q.dst a) [reverse a]) = _
  rw [PathChart.single, LinearEquiv.apply_symm_apply]
  all_goals
    funext p
    by_cases h : p.start = Q.dst a ∧ p.arrows = [reverse a]
    · simp [single, h]
    · simp [single, h]

theorem originalPCReverse_degree (a : J) :
    homogeneous (-1) (chart.values (originalPCReverse E a)) := by
  have h : single (k:=k) (q:=Q) (Q.dst a) [reverse a] =
      atom (k:=k) (q:=gamma Q) (Q.dst a) [reverse a] := by
    funext p
    by_cases hp : p.start = Q.dst a ∧ p.arrows = [reverse a]
    · simp [single, atom, hp]
    · simp [single, atom, hp]
  have hd : -(CompletedPathProduct.wordDegree (gamma Q) [reverse a] : ℤ) = -1 := rfl
  rw [originalPCReverse_coeff, h, ← hd]
  exact atom_grade (k:=k) (q:=gamma Q) (Q.dst a) [reverse a]

theorem originalPCReverse_d_read (W : Series k J) :
    (∀ a p, (E.differential.pathChart (none : Option Unit)).values
      (((E.differential.pc (none : Option Unit)).space.data.pc.d) (originalPCReverse E a)) p =
        originalNegativeReverseCoeff Q W a p) ↔
    (∀ a p, E.d (single (q:=Q) (Q.dst a) [reverse a]) p = -gradient Q W a p) := by
  have hf (a : J) : (E.differential.pathChart (none : Option Unit)).values
      (((E.differential.pc (none : Option Unit)).space.data.pc.d) (originalPCReverse E a)) =
      E.d (single (q:=Q) (Q.dst a) [reverse a]) := by
    rw [E.read_d, originalPCReverse_coeff]
  constructor
  · intro h a p
    simpa only [hf a, originalNegativeReverseCoeff_eq] using h a p
  · intro h a p
    rw [hf a, originalNegativeReverseCoeff_eq]
    exact h a p

theorem originalPCReverse_d_sign_normalized (W : Series k J)
    (h : ∀ a p, (E.differential.pathChart (none : Option Unit)).values
      (((E.differential.pc (none : Option Unit)).space.data.pc.d) (originalPCReverse E a)) p =
        originalNegativeReverseCoeff Q W a p) :
    ∀ a p, E.d (single (q:=Q) (Q.dst a) [reverse a]) p = gradient Q (-W) a p :=
  fun a p => ((originalPCReverse_d_read E W).mp h a p).trans (gradient_neg W a p).symm

#print axioms originalNegativeReverseCoeff_eq
#print axioms originalPCReverse_degree
#print axioms originalPCReverse_d_read
#print axioms originalPCReverse_d_sign_normalized
end HigherReconstruction.PCDual.GZ.Literal
end
