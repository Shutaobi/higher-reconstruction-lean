import D5GeoActualCartanFibreCoefficientMap
import D5GeoActualCartanFibreFiniteType

/-! The literal universal Cartan polynomial over the five original
parameters, with its actual coefficient evaluation and principal
equation ideal at every b. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u v
variable {A : Type u} {K : Type v} [CommRing A] [Field K]

def ActualCartanPolynomialOver (b : Vec A) : MvPolynomial (Fin 3) A :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
    MvPolynomial.C (2 * orbitProduct b) * MvPolynomial.X 2 +
    (familyG b).eval₂ MvPolynomial.C (MvPolynomial.X 1)

theorem actualCartanPolynomialOver_field (b : Vec K) :
    ActualCartanPolynomialOver b = ActualCartanFibrePolynomial b := rfl

private theorem cartanMvPolynomial_eval₂_map_Y (f : A →+* K) (g : Polynomial A) :
    MvPolynomial.map f (g.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 3))) =
      g.eval₂ (MvPolynomial.C.comp f) (MvPolynomial.X (1 : Fin 3)) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, map_mul, map_pow, MvPolynomial.map_C,
      MvPolynomial.map_X, RingHom.comp_apply]

theorem actualCartanPolynomialOver_map (f : A →+* K) (b : Vec A) :
    MvPolynomial.map f (ActualCartanPolynomialOver b) = ActualCartanPolynomialOver (fun j => f (b j)) := by
  simp only [ActualCartanPolynomialOver, map_add, map_mul, map_pow, MvPolynomial.map_C,
    MvPolynomial.map_X, map_ofNat, actualCartanOrbitProduct_map, cartanMvPolynomial_eval₂_map_Y]
  rw [cartanPolynomial_eval₂_coeff_map, actualCartanFamilyG_map]

abbrev ActualCartanParameterRing (K : Type v) [CommRing K] := MvPolynomial Index K

def actualCartanUniversalRoot (K : Type v) [CommRing K] : Vec (ActualCartanParameterRing K) :=
  MvPolynomial.X

def actualCartanUniversalEquation (K : Type v) [CommRing K] :
    MvPolynomial (Fin 3) (ActualCartanParameterRing K) :=
  ActualCartanPolynomialOver (actualCartanUniversalRoot K)

abbrev ActualCartanUniversalIdeal (K : Type v) [CommRing K] :
    Ideal (MvPolynomial (Fin 3) (ActualCartanParameterRing K)) :=
  Ideal.span {actualCartanUniversalEquation K}

abbrev ActualCartanUniversalRing (K : Type v) [CommRing K] :=
  MvPolynomial (Fin 3) (ActualCartanParameterRing K) ⧸ ActualCartanUniversalIdeal K

def actualCartanParameterEval (b : Vec K) : ActualCartanParameterRing K →+* K :=
  MvPolynomial.eval b

theorem actualCartanParameterEval_root (b : Vec K) (j : Index) :
    actualCartanParameterEval b (actualCartanUniversalRoot K j) = b j :=
  MvPolynomial.eval_X j

theorem actualCartanUniversalEquation_eval (b : Vec K) :
    MvPolynomial.map (actualCartanParameterEval b) (actualCartanUniversalEquation K) =
      ActualCartanFibrePolynomial b := by
  have hb : (fun j => actualCartanParameterEval b (actualCartanUniversalRoot K j)) = b := by
    funext j
    exact actualCartanParameterEval_root b j
  rw [actualCartanUniversalEquation, actualCartanPolynomialOver_map, hb, actualCartanPolynomialOver_field]

theorem actualCartanUniversalIdeal_eval (b : Vec K) :
    (ActualCartanUniversalIdeal K).map (MvPolynomial.map (actualCartanParameterEval b)) =
      ActualCartanFibreIdeal b := by
  unfold ActualCartanUniversalIdeal ActualCartanFibreIdeal
  rw [Ideal.map_span, Set.image_singleton, actualCartanUniversalEquation_eval]

#print axioms actualCartanPolynomialOver_map
#print axioms actualCartanParameterEval_root
#print axioms actualCartanUniversalEquation_eval
#print axioms actualCartanUniversalIdeal_eval
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
