import HigherReconstruction.D5GeoOrbit

/-!
# Signed permutations and scaling on the literal D₅ equation

The `divX` polynomial is treated before evaluation, so there is never
a hypothesis that the surface coordinate y is nonzero.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

variable {A : Type*} [CommRing A]

open Polynomial (X C)

def familyF (b : Vec A) : Polynomial A := ∏ i, (X - C (b i ^ 2))
def familyG (b : Vec A) : Polynomial A := (familyF b).divX
def familyH (b : Vec A) (x y z : A) := x^2 + y*z^2 + 2*orbitProduct b*z + (familyG b).eval y

theorem family_relation (b : Vec A) :
    X * familyG b = familyF b - C ((familyF b).eval 0) := by
  rw [eq_sub_iff_add_eq,← Polynomial.coeff_zero_eq_eval_zero]
  exact Polynomial.X_mul_divX_add _

theorem family_eval (b : Vec A) (y : A) :
    y * (familyG b).eval y = (familyF b).eval y - (familyF b).eval 0 := by
  have e := congrArg (Polynomial.eval y) (family_relation b)
  rwa [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_C] at e

theorem family_zero (b : Vec A) : (familyF b).eval 0 = -(orbitProduct b)^2 := by
  rw [familyF,Polynomial.eval_prod,orbitProduct,Fin.prod_univ_five,Fin.prod_univ_five]
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  ring

theorem product_square (ε : Vec A) (he : ∀ i, ε i^2 = 1) :
    (orbitProduct ε)^2 = 1 := by rw [orbitProduct,← Finset.prod_pow];simp [he]

variable {s : A} {p : Equiv.Perm Index} {ε b b' : Vec A}

theorem scale_product (h : ∀ i, b' (p i) = s * ε i * b i) :
    orbitProduct b' = s^5 * orbitProduct ε * orbitProduct b := by
  unfold orbitProduct
  rw [← Equiv.prod_comp p b']
  simp only [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Index]

theorem scale_F (he : ∀ i, ε i^2 = 1) (h : ∀ i, b' (p i) = s * ε i * b i) :
    (familyF b').comp (C s ^ 2 * X) = C s ^ 10 * familyF b := by
  have e (i : Index) : (X - C (b' (p i) ^ 2)).comp (C s ^ 2 * X) =
      C s ^ 2 * (X - C (b i ^ 2)) := by
    rw [Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp,h,mul_pow,mul_pow,he,
      mul_one,map_mul,map_pow,mul_sub]
  unfold familyF
  rw [← Equiv.prod_comp p (fun i => X - C (b' i ^ 2)),Polynomial.prod_comp]
  simp only [e,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Index,← pow_mul]

theorem scale_const (he : ∀ i, ε i^2 = 1) (h : ∀ i, b' (p i) = s * ε i * b i) :
    (familyF b').eval 0 = s^10 * (familyF b).eval 0 := by
  rw [family_zero,family_zero,scale_product h,mul_pow,mul_pow,product_square ε he]
  ring


end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
