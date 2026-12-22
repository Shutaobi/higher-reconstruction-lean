import HigherReconstruction.DiagonalSelectedWholeAnchor
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation HHBarMap Characteristic.Unfold
variable {k A O : Type} [Field k] {H : Incidence A O} {x : O} {J : ℤ → Type}
  (P : AnchoredArrow k A (Sigma J) H x) (g : A → ℤ) (V : P.Valid g (susp J))

/-- Equality on the actual unary coefficients after composition with the
literal one-object inclusion. It identifies the right comparison square
with the first Taylor term of the selected whole functor. -/
theorem wholeTerms_unary (v : Letters k (Sigma J)) :
    unary (wholeTerms P) v = Corner.letters H x (unary P.arrow v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a s =>
    simp only [unary, Finsupp.linearCombination_single, map_smul,wholeTerms]

theorem wholeTerms_read_degree (n : ℤ) (y : Fiber k (susp J) (n-1)) :
    unary (wholeTerms P) y.val = Corner.letters H x (((cornerFirst P g V).app n) y).val :=
  wholeTerms_unary P y.val

#print axioms wholeTerms_unary
#print axioms wholeTerms_read_degree
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
