import Mathlib.Algebra.Ring.Hom.Defs

/-! The two-sided linear-in-the-middle sandwich of a ring hom,
as an additive map on independent ring carriers. Its zero/add
facts are proved here, not by rewriting a concrete quotient. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
universe u v
variable {A : Type u} {B : Type v} [Ring A] [Ring B]

def ringHom_sandwichAddHom (j : A →+* B) (p : B) : A →+ B where
  toFun x := p * j x * p
  map_zero' := by
    change p * j 0 * p = 0
    rw [map_zero j, mul_zero, zero_mul]
  map_add' x y := by
    change p * j (x + y) * p = p * j x * p + p * j y * p
    rw [map_add j, mul_add, add_mul]

theorem ringHom_sandwichAddHom_apply (j : A →+* B) (p : B) (x : A) :
    ringHom_sandwichAddHom j p x = p * j x * p := rfl

theorem ringHom_sandwichAddHom_zero (j : A →+* B) (p : B) :
    ringHom_sandwichAddHom j p 0 = 0 :=
  (ringHom_sandwichAddHom j p).map_zero

theorem ringHom_sandwichAddHom_add_eq_zero (j : A →+* B) (p : B) (u w : A)
    (hu : ringHom_sandwichAddHom j p u = 0)
    (hw : ringHom_sandwichAddHom j p w = 0) :
    ringHom_sandwichAddHom j p (u + w) = 0 := by
  let m := ringHom_sandwichAddHom j p
  change m (u + w) = 0
  exact (m.map_add u w).trans ((congrArg₂ (fun x y : B => x + y) hu hw).trans (zero_add 0))

#print axioms ringHom_sandwichAddHom_apply
#print axioms ringHom_sandwichAddHom_zero
#print axioms ringHom_sandwichAddHom_add_eq_zero
end HigherReconstruction.FiniteQuotient.Recognition
