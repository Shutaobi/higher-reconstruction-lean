import HigherReconstruction.HHAngularCFReference
import HigherReconstruction.OddRoofPowerMixed
/-! Cattaneo–Felder A.8, (7), using the invariant tensor convention
of A.2. This is an explicit hypothesis at polynomial keys over the
specified chart measure. No assertion of it for arbitrary measures. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.BarCoderivation
variable [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

open Grid.Sym.Power
open Ordinary

def TaylorAt : Grid.Table P := fun js =>
  if js = [] then Taylor.mu₀ P
  else Grid.Sym.Power.evaluate (raw A o P) js.length (polarized k js.get)

theorem TaylorAt_empty : TaylorAt A o P [] = Taylor.mu₀ P := if_pos rfl

theorem TaylorAt_positive (js : List (Key I)) (h : js ≠ []) :
    TaylorAt A o P js = (Cubic.selected A o P).map js := by
  rw [TaylorAt,if_neg h,evaluate_word,List.ofFn_get,← raw_eq A o P]
  rfl

theorem TaylorAt_tensor (j : Fin n → Key I) (hn : 0 < n) :
    TaylorAt A o P (List.ofFn j) =
      (n.factorial : k)⁻¹ • rowMap (raw A o P) n (polarized k j).val := by
  rw [TaylorAt_positive A o P _ (by simp [Nat.ne_of_gt hn]),
    ← evaluate_fixed,evaluate_word,← raw_eq A o P]
  rfl

/-- The local analytic input in the specified monomial basis:
Q₂ ∘ ΔU = U ∘ Q₂ on signed invariant tensors of polynomial
monomials, at polynomial ground arguments. Measured top graphs are
given by [raw]; neither weights, a Laurent hypothesis, a separate
angular identity for mixed diagrams nor a cutoff are quantified here. -/
def A5 : Prop := PolarizedIdentity o (TaylorAt A o P)

theorem polynomial_iff :
    A5 A o P ↔ (Cubic.selected A o P).PolynomialIdentity := by
  rw [A5,polarized_iff]
  apply transport (Cubic.selected A o P) _ (TaylorAt_empty A o P)
  intro js ne _ _ _
  rw [TaylorAt_positive A o P js ne]

theorem ordered_iff
    (sym : ∀ w : List (E P), Grounded w → Grid.Sym.PolynomialAt (raw A o P) w) :
    PolarizedIdentity o (augment (raw A o P)) ↔ A5 A o P := by
  rw [polynomial_iff]
  apply ordered_chart (Cubic.selected A o P) _ (by simp [augment])
  · intro js ne _ _ _
    rw [augment,if_neg ne,← raw_eq A o P]
    rfl
  · rw [← raw_eq A o P] at sym;exact sym

#print axioms TaylorAt_empty
#print axioms TaylorAt_positive
#print axioms TaylorAt_tensor
#print axioms polynomial_iff
#print axioms ordered_iff
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
