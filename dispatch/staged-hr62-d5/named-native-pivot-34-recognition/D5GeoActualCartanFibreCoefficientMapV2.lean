import D5GeoActualCartanFibrePolynomial
import HigherReconstruction.D5GeoMirror

/-! Literal Cartan coefficients under a field extension. The marked
equation agrees with coefficient extension, not just with a new
polynomial having the same K-rational zero set. -/
open Polynomial
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u v w
section Coefficients
variable {K : Type u} {L : Type v} [CommRing K] [Field L]

theorem actualCartanOrbitProduct_map (f : K →+* L) (b : Vec K) :
    f (orbitProduct b) = orbitProduct (fun i => f (b i)) := by
  unfold orbitProduct
  rw [map_prod]

theorem actualCartanFamilyF_map (f : K →+* L) (b : Vec K) :
    (familyF b).map f = familyF (fun i => f (b i)) := by
  have h (i : Index) : (X - C (b i ^ 2)).map f = X - C (f (b i) ^ 2) := by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_pow]
  unfold familyF
  rw [Polynomial.map_prod]
  exact Finset.prod_congr rfl (fun i _ => h i)

theorem actualCartanFamilyG_map (f : K →+* L) (b : Vec K) :
    (familyG b).map f = familyG (fun i => f (b i)) := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero : (X : Polynomial L) ≠ 0)
  calc
    X * (familyG b).map f = (X * familyG b).map f := by rw [Polynomial.map_mul, Polynomial.map_X]
    _ = (familyF b - C ((familyF b).eval 0)).map f :=
      congrArg (Polynomial.map f) (family_relation b)
    _ = X * familyG (fun i => f (b i)) := by
      rw [Polynomial.map_sub, Polynomial.map_C, actualCartanFamilyF_map, family_zero b,
        map_neg, map_pow, actualCartanOrbitProduct_map, ← family_zero, ← family_relation]

theorem cartanPolynomial_eval₂_coeff_map
    {A : Type w} [CommRing A] (p : Polynomial K) (f : K →+* L) (g : L →+* A) (x : A) :
    p.eval₂ (g.comp f) x = (p.map f).eval₂ g x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, Polynomial.map_add, hp, hq]
  | monomial n a => simp only [Polynomial.eval₂_monomial, Polynomial.map_monomial, RingHom.comp_apply]

end Coefficients

variable {K : Type u} {L : Type v} [Field K] [Field L]

theorem actualCartanFibrePolynomial_map (f : K →+* L) (b : Vec K) :
    MvPolynomial.map f (ActualCartanFibrePolynomial b) = ActualCartanFibrePolynomial (fun i => f (b i)) := by
  change MvPolynomial.eval₂Hom (MvPolynomial.C.comp f) MvPolynomial.X (ActualCartanFibrePolynomial b) = _
  rw [actualCartanFibrePolynomial_read, cartanPolynomial_eval₂_coeff_map, actualCartanFamilyG_map]
  simp only [ActualCartanFibrePolynomial, RingHom.comp_apply, map_mul, map_ofNat, actualCartanOrbitProduct_map]

theorem actualCartanMirror_map_iff (f : K →+* L) (b : Vec K) :
    Mirror (fun i => f (b i)) ↔ Mirror b := by
  constructor
  · rintro ⟨i, j, hij, h | h⟩
    · exact ⟨i, j, hij, Or.inl (f.injective h)⟩
    · exact ⟨i, j, hij, Or.inr (f.injective (h.trans (map_neg f _).symm))⟩
  · rintro ⟨i, j, hij, h | h⟩
    · exact ⟨i, j, hij, Or.inl (congrArg f h)⟩
    · exact ⟨i, j, hij, Or.inr ((congrArg f h).trans (map_neg f _))⟩

#print axioms actualCartanOrbitProduct_map
#print axioms actualCartanFamilyF_map
#print axioms actualCartanFamilyG_map
#print axioms actualCartanFibrePolynomial_map
#print axioms actualCartanMirror_map_iff
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
