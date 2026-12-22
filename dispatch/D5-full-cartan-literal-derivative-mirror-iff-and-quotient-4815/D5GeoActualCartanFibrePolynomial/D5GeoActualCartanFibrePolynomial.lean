import HigherReconstruction.D5GeoCartan
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

/-! The actual Cartan fibre equation. The three variables are the manuscript's
X, Y, Z, in that order; evaluation is proved against the existing familyH. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u v w
variable {K : Type u} [Field K]

def ActualCartanFibrePolynomial (b : Vec K) : MvPolynomial (Fin 3) K :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
    MvPolynomial.C (2 * orbitProduct b) * MvPolynomial.X 2 +
    (familyG b).eval₂ MvPolynomial.C (MvPolynomial.X 1)

def actualCartanFibrePoint (x y z : K) (j : Fin 3) : K :=
  if j = 0 then x else if j = 1 then y else z

omit [Field K] in
theorem actualCartanFibrePoint_x (x y z : K) : actualCartanFibrePoint x y z 0 = x := rfl
omit [Field K] in
theorem actualCartanFibrePoint_y (x y z : K) : actualCartanFibrePoint x y z 1 = y := rfl
omit [Field K] in
theorem actualCartanFibrePoint_z (x y z : K) : actualCartanFibrePoint x y z 2 = z := rfl

private theorem cartanPolynomial_eval₂_map
    {A : Type v} {B : Type w} [CommRing A] [CommRing B]
    (p : Polynomial K) (f : K →+* A) (g : A →+* B) (x : A) :
    g (p.eval₂ f x) = p.eval₂ (g.comp f) (g x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq]
  | monomial n a => simp only [Polynomial.eval₂_monomial, map_mul, map_pow, RingHom.comp_apply]

theorem actualCartanFibrePolynomial_read {A : Type v} [CommRing A]
    (b : Vec K) (f : K →+* A) (a : Fin 3 → A) :
    MvPolynomial.eval₂Hom f a (ActualCartanFibrePolynomial b) =
      a 0 ^ 2 + a 1 * a 2 ^ 2 + f (2 * orbitProduct b) * a 2 + (familyG b).eval₂ f (a 1) := by
  have hc : (MvPolynomial.eval₂Hom f a).comp
      (MvPolynomial.C : K →+* MvPolynomial (Fin 3) K) = f := by
    apply RingHom.ext
    intro k
    exact MvPolynomial.eval₂Hom_C f a k
  simp only [ActualCartanFibrePolynomial, map_add, map_mul, map_pow,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  rw [cartanPolynomial_eval₂_map, hc, MvPolynomial.eval₂Hom_X']

theorem actualCartanFibrePolynomial_eval (b : Vec K) (x y z : K) :
    MvPolynomial.eval (actualCartanFibrePoint x y z) (ActualCartanFibrePolynomial b) =
      familyH b x y z := by
  change MvPolynomial.eval₂Hom (RingHom.id K) (actualCartanFibrePoint x y z)
    (ActualCartanFibrePolynomial b) = _
  rw [actualCartanFibrePolynomial_read]
  rfl

theorem actualCartanFibrePolynomial_ne_zero (b : Vec K) : ActualCartanFibrePolynomial b ≠ 0 := by
  intro e
  have h0 : familyH b 0 0 0 = 0 := by
    rw [← actualCartanFibrePolynomial_eval b 0 0 0, e, map_zero]
  have h1 : familyH b 1 0 0 = 0 := by
    rw [← actualCartanFibrePolynomial_eval b 1 0 0, e, map_zero]
  have h : familyH b 1 0 0 - familyH b 0 0 0 = (1 : K) := by
    unfold familyH
    ring
  rw [h1, h0, sub_zero] at h
  exact one_ne_zero h.symm

#print axioms actualCartanFibrePolynomial_read
#print axioms actualCartanFibrePolynomial_eval
#print axioms actualCartanFibrePolynomial_ne_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
