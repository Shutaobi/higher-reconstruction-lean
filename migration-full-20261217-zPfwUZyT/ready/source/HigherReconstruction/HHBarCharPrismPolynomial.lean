import HigherReconstruction.HHBarCharPrismClass
import HigherReconstruction.HHBarCharPolynomial

/-!
Polynomiality is local on inputs. No tensor-interchange is assumed
for products of all cochain arities. Even without a global bound on
the nilpotence of ad, the evaluated coefficients vanish eventually.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Prism
variable {D : RawDG k g}

variable {W : Odd D} (z : Relative W p) (E : StrictUnit D)


def polynomial (i : Bool) : ℕ →₀ D.bar.H p :=
  Finsupp.onFinset (Finset.range (output_finite z i).choose) (output z i) (by
    intro n h
    exact Finset.mem_range.mpr (lt_of_not_ge fun hn => h ((output_finite z i).choose_spec n hn)))

theorem polynomial_apply (i : Bool) (r : ℕ) : polynomial z i r = output z i r := rfl

variable [CharZero k] {x : D.bar.HH p} {m : ℕ}

include E

theorem projected_finite (ext : Extends z x) :
    ∃ N, ∀ n ≥ N, D.bar.expCoeff W.cycle x n = 0 := by
  obtain ⟨N,h⟩ := output_finite z true
  exact ⟨N,fun n hn => (coefficient z E ext n).symm.trans (h n hn)⟩

theorem lift_independent (ext : Extends z x) {z' : Relative W p} (h : Extends z' x) :
    polynomial z true = polynomial z' true := by
  apply Finsupp.ext
  intro n
  exact (coefficient z E ext n).trans (coefficient z' E h n).symm

theorem polynomial_exp (ext : Extends z x) (h : D.bar.Expires m W.cycle) :
    polynomial z true = D.bar.exponential h x := by
  apply Finsupp.ext
  intro n
  exact coefficient z E ext n

theorem scalar_exp (ext : Extends z x) (h : D.bar.Expires m W.cycle) (t : k) :
    Polynomial.value t (polynomial z true) =
      D.bar.chi p (D.bar.expAt m W.cycle x t) := by
  rw [polynomial_exp z E ext h,D.bar.specialize]

#print axioms projected_finite
#print axioms lift_independent
#print axioms scalar_exp
end Prism
end HigherReconstruction.Characteristic.DiagonalBar
