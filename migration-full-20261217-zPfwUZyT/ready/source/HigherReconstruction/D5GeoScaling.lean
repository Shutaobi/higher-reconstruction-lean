import HigherReconstruction.D5GeoCartan

/-!
# Homogeneity and compensation for odd sign changes

The parameter ring may have zero-divisors. We need only that the
scale be a unit, as when a nonzero field scalar is mapped into the
formal disk. Cancellation of X uses coefficient extraction.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

variable {A : Type*} [CommRing A]

open Polynomial (X C)


variable {s : A} {p : Equiv.Perm Index} {ε b b' : Vec A}

theorem scale_G (hs : IsUnit s) (he : ∀ i, ε i^2 = 1) (h : ∀ i, b' (p i) = s * ε i * b i) :
    (familyG b').comp (C s ^ 2 * X) = C s ^ 8 * familyG b := by
  have h1 := congrArg (fun f : Polynomial A => f.comp (C s ^ 2 * X)) (family_relation b')
  change (X * familyG b').comp _ = (familyF b' - C ((familyF b').eval 0)).comp _ at h1
  rw [Polynomial.mul_comp,Polynomial.X_comp,Polynomial.sub_comp,Polynomial.C_comp,
    scale_F he h,scale_const he h,map_mul,map_pow,← mul_sub,← family_relation] at h1
  have h2 : X * (familyG b').comp (C s ^ 2 * X) = X * (C s ^ 8 * familyG b) := by
    apply ((hs.map (C : A →+* Polynomial A)).pow 2).mul_left_cancel
    rw [← mul_assoc,h1]
    ring
  ext n
  rw [← Polynomial.coeff_X_mul _ n,h2,Polynomial.coeff_X_mul]

theorem scale_G_eval (hs : IsUnit s) (he : ∀ i, ε i^2 = 1) (h : ∀ i, b' (p i) = s * ε i * b i)
    (y : A) :
    (familyG b').eval (s^2*y) = s^8*(familyG b).eval y := by
  have e := congrArg (Polynomial.eval y) (scale_G hs he h)
  simpa only [Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C] using e

theorem scale_H (hs : IsUnit s) (he : ∀ i, ε i^2 = 1) (h : ∀ i, b' (p i) = s * ε i * b i)
    (x y z : A) :
    familyH b' (s^4*x) (s^2*y) (s^3*orbitProduct ε*z) = s^8*familyH b x y z := by
  rw [familyH,familyH,scale_product h,scale_G_eval hs he h]
  have sq := product_square ε he
  calc
    _ = s^8 * (x^2 + y*(orbitProduct ε)^2*z^2 +
        2*(orbitProduct ε)^2*orbitProduct b*z + (familyG b).eval y) := by ring
    _ = _ := by rw [sq];ring


end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
