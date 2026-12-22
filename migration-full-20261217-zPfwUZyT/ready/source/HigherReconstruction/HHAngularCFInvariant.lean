import HigherReconstruction.HHAngularCFEnumeration
import HigherReconstruction.OddRoofNormCF
import HigherReconstruction.OddRoofSymPolynomial
/-! Literal invariant-tensor reading of the polynomial Stokes identity.
The input is on the unnormalized invariant tensor of each selected pair,
the output on the invariant tensor of deconcatenations; no signs or
division conventions are additional inputs. -/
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

open Grid.Sym.Norm Ordinary
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded

def pairQ (o : Weight.Labels I) (k : Type) [Field k] [CharZero k] (a b : Key I) :=
  Q₂ (poly k o) (poly_symmetric k o)
    (invariant (Grid.deg a) (Grid.deg b) (Cut.keyAtom a (1:k)) (Cut.keyAtom b (1:k)))

theorem pairQ_eq (o : Weight.Labels I) (a b : Key I) :
    pairQ o k a b = Grid.pair o k a b :=
  Q₂_poly o (Grid.atom k a) (Grid.atom k b)

def innerQ (U : Grid.Table P) (o : Weight.Labels I) (j : Fin n → Key I) : Arrays P :=
  ∑ p : Ordered n, Weight.χ k (exponent j p) •
    (∑ t ∈ support₂ o k (j p.val.1) (j p.val.2),
        Weight.entry t (pairQ o k (j p.val.1) (j p.val.2)) •
          U (t::Grid.sublist j (mark p)ᶜ))

def outerQ (U : Grid.Table P) (j : Fin n → Key I) : Arrays P :=
  Q₂ (cochain P) (cochain_symmetric P) (rowTensor U j)

theorem outer_shuffle (U : Grid.Table P) (j : Fin n → Key I) :
    outerQ U j = (2:k)⁻¹ • Grid.Sym.orderedFaces j (Grid.outside U) := by
  rw [outerQ,evaluate_rows,Grid.Sym.signed_sum k j (Grid.outside U)]
  rfl

theorem outer_pair (U : Grid.Table P) (j : Fin n → Key I) (i : Fin n) :
    outerQ U j = unordered U j i := by
  rw [outerQ,evaluate_rows,← polarization U j i]
  rfl

theorem inner_pairs (U : Grid.Table P) (o : Weight.Labels I) (j : Fin n → Key I) :
    innerQ U o j = source U o j := by
  simp only [innerQ,pairQ_eq,source]

/-- On polynomial monomials, compute the source contraction on
invariant pairs, and the target contraction on the full invariant
tensor. The latter contains U₀ exactly as in A.8 (7). -/
def PolarizedIdentity (o : Weight.Labels I) (U : Grid.Table P) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (j : Fin n → Key I), (∀ i,0 ≤ (j i).r) →
    Equal (outerQ U j) (innerQ U o j)

theorem polarized_iff (o : Weight.Labels I) (U : Grid.Table P) :
    PolarizedIdentity o U ↔ Equation o U := by
  rw [equation_iff]
  unfold PolarizedIdentity OrderedEquation
  simp only [inner_pairs,outerQ,evaluate_rows]
  rfl

variable [LinearOrder K] (C : Charts K P)

theorem pointed_iff :
    PolarizedIdentity C.labels (augment (Ordinary.cut C.map)) ↔ C.PolynomialIdentity := by
  rw [polarized_iff,charts_iff]

/-- If the *ordered* table already exchanges adjacent polynomial
inputs with the right signs, no extra averaging is applied even in
the nested words. -/
theorem ordered_chart (U : Grid.Table P)
    (unit : U [] = Taylor.mu₀ P)
    (e : ∀ js, js ≠ [] → Keys js → Equal (C.program.table C.labels js) (U js))
    (sym : ∀ w : List (E P), Grounded w → Grid.Sym.PolynomialAt (C.program.table C.labels) w) :
    PolarizedIdentity C.labels U ↔ C.PolynomialIdentity := by
  rw [polarized_iff]
  apply transport C U unit
  intro js ne hj w hw
  exact (Grid.Sym.average_eq_at _ w (sym w hw) js hj).trans (e js ne hj w hw)

#print axioms pairQ_eq
#print axioms outer_shuffle
#print axioms outer_pair
#print axioms inner_pairs
#print axioms polarized_iff
#print axioms pointed_iff
#print axioms ordered_chart
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
