import D5GeoActualCartanDeformationPolynomial
import D5GeoActualCartanDeformationWeights
import D5GeoActualCartanUniversalFibreMaps

/-! The exact nested coordinate read of the literal original Cartan
quotient, over a ring as well as a field. In particular this accepts
polynomial-valued coordinates for a genuine A¹ orbit. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u v
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

theorem actualCartanPolynomialOver_map_commRing (g : R →+* A) (b : Vec R) :
    MvPolynomial.map g (ActualCartanPolynomialOver b) =
      ActualCartanPolynomialOver (fun j => g (b j)) := by
  have h : g ∘ actualD5DeformationCoordinates b =
      actualD5DeformationCoordinates (fun j => g (b j)) := by
    funext j
    exact (actualD5DeformationCoordinates_map g b j).symm
  calc
    _ = MvPolynomial.map g (actualD5DeformationPolynomial (actualD5DeformationCoordinates b)) :=
      congrArg (MvPolynomial.map g) (actualD5DeformationPolynomial_specializes b).symm
    _ = actualD5DeformationPolynomial (g ∘ actualD5DeformationCoordinates b) :=
      actualD5DeformationPolynomial_map g _
    _ = _ := by rw [h, actualD5DeformationPolynomial_specializes]

variable {K : Type u} [Field K]

def actualCartanUniversalCoordinateEval (k : K →+* A) (b : Vec A) (x : Fin 3 → A) :
    MvPolynomial (Fin 3) (ActualCartanParameterRing K) →+* A :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom k b) x

theorem actualCartanUniversalCoordinateEval_equation (k : K →+* A) (b : Vec A) (x : Fin 3 → A) :
    actualCartanUniversalCoordinateEval k b x (actualCartanUniversalEquation K) =
      MvPolynomial.eval x (ActualCartanPolynomialOver b) := by
  have h : (fun j => MvPolynomial.eval₂Hom k b (actualCartanUniversalRoot K j)) = b :=
    funext (fun j => MvPolynomial.eval₂Hom_X' _ _ j)
  change MvPolynomial.eval₂ (MvPolynomial.eval₂Hom k b) x (actualCartanUniversalEquation K) = _
  rw [MvPolynomial.eval₂_eq_eval_map, actualCartanUniversalEquation,
    actualCartanPolynomialOver_map_commRing, h]

def actualCartanUniversalPointOfCoordinates (k : K →+* A) (b : Vec A) (x : Fin 3 → A)
    (h : MvPolynomial.eval x (ActualCartanPolynomialOver b) = 0) : ActualCartanUniversalRing K →+* A :=
  Ideal.Quotient.lift (ActualCartanUniversalIdeal K) (actualCartanUniversalCoordinateEval k b x) (by
    have hk : ActualCartanUniversalIdeal K ≤ RingHom.ker (actualCartanUniversalCoordinateEval k b x) := by
      apply Ideal.span_le.mpr
      intro q hq
      have hz : q = actualCartanUniversalEquation K := Set.mem_singleton_iff.mp hq
      subst q
      change actualCartanUniversalEquation K ∈ RingHom.ker (actualCartanUniversalCoordinateEval k b x)
      exact RingHom.mem_ker.mpr ((actualCartanUniversalCoordinateEval_equation k b x).trans h)
    exact fun a ha => RingHom.mem_ker.mp (hk ha))

theorem actualCartanUniversalPointOfCoordinates_mk (k : K →+* A) (b : Vec A) (x : Fin 3 → A)
    (h : MvPolynomial.eval x (ActualCartanPolynomialOver b) = 0)
    (a : MvPolynomial (Fin 3) (ActualCartanParameterRing K)) :
    actualCartanUniversalPointOfCoordinates k b x h (Ideal.Quotient.mk (ActualCartanUniversalIdeal K) a) =
      actualCartanUniversalCoordinateEval k b x a :=
  Ideal.Quotient.lift_mk _ _ _

#print axioms actualCartanPolynomialOver_map_commRing
#print axioms actualCartanUniversalCoordinateEval_equation
#print axioms actualCartanUniversalPointOfCoordinates_mk
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
end
