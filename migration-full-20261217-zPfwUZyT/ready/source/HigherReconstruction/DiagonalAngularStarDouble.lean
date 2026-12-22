import HigherReconstruction.DiagonalAngularStarBinary
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

/-- Bilinear extension of the *actual* coefficients; hence independent of
a choice of oriented exterior words in the palette. -/
def readTwo (u : Arrays B) : Exterior k I →ₗ[k] Exterior k I →ₗ[k] Exterior k I :=
  B.basic.constr k (fun z => B.basic.constr k (fun w =>
    B.basic.repr.symm (u [z,w])))

theorem readTwo_basis (u : Arrays B) (z w : E B) :
    readTwo B u (B.basic z) (B.basic w) = B.basic.repr.symm (u [z,w]) := by
  rw [readTwo,Module.Basis.constr_basis,Module.Basis.constr_basis]

def expression (i : I) (r : ℤ) : Exterior k I →ₗ[k] Exterior k I →ₗ[k] Exterior k I :=
  period k r • (2:k)⁻¹ •
    ((LinearMap.mul k (Exterior k I)).compl₁₂ (-(D k i).comp grade) (euler B) +
      (LinearMap.mul k (Exterior k I)).compl₁₂ (euler B) (D k i))

theorem expression_at (i : I) (r : ℤ) (x y : Exterior k I) :
    expression B i r x y =
      period k r • (2:k)⁻¹ • (-(D k i (grade x)) * euler B y + euler B x * D k i y) := by
  simp only [expression,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.compl₁₂_apply,
    LinearMap.comp_apply,LinearMap.neg_apply]
  rfl

def mixedKey (i : I) (r : ℤ) : Weight.Key I := ⟨{none},r,Finsupp.single i 1⟩

theorem arity_two (i : I) (r : ℤ) :
    readTwo B (Cut.singleton B o (mixedKey i r)) = expression B i r := by
  apply B.basic.ext
  intro z
  apply B.basic.ext
  intro w
  have a : [z,w] = List.ofFn (pair z w) := by
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
    rfl
  have c : B.basic ∘ pair z w = pair (B.basic z) (B.basic w) := by
    funext j
    simp only [Function.comp_apply,pair,apply_ite B.basic]
  have h : Weight.aboveCount o none {none} = 0 := by
    rw [Weight.aboveCount,Finset.filter_singleton]
    simp
  rw [readTwo_basis,a,mixedKey,← pair_key i r,Cut.singleton_read,Cut.eulerTerm,
    c,binary,Weight.CellLink.vector_unit,pair_key,map_smul,LinearEquiv.symm_apply_apply,
    expression_at]
  simp [Weight.χ,Cut.reorderEuler,h]

theorem mixed_value (i : I) (r : ℤ) (x y : Exterior k I) :
    readTwo B (Cut.singleton B o (mixedKey i r)) x y =
      period k r • (2:k)⁻¹ • (-(D k i (grade x)) * euler B y + euler B x * D k i y) := by
  rw [arity_two,expression_at]

#print axioms readTwo_basis
#print axioms arity_two
#print axioms mixed_value

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

