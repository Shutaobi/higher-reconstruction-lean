import D5GeoActualCartanUniversalEquation

/-! Both actual maps of the Cartan specialization square, preserving
the marked parameter scalar and X, Y, Z. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u
variable {K : Type u} [Field K]

def actualCartanUniversalScalar : ActualCartanParameterRing K →+* ActualCartanUniversalRing K :=
  (Ideal.Quotient.mk (ActualCartanUniversalIdeal K)).comp MvPolynomial.C

def actualCartanFibreSpecialization (b : Vec K) : ActualCartanUniversalRing K →+* ActualCartanFibreRing b := by
  let f : MvPolynomial (Fin 3) (ActualCartanParameterRing K) →+* ActualCartanFibreRing b :=
    (Ideal.Quotient.mk (ActualCartanFibreIdeal b)).comp (MvPolynomial.map (actualCartanParameterEval b))
  refine Ideal.Quotient.lift _ f ?_
  have h : ActualCartanUniversalIdeal K ≤ RingHom.ker f := by
    apply Ideal.span_le.2
    rintro a ha
    have ha' : a = actualCartanUniversalEquation K := Set.mem_singleton_iff.mp ha
    subst a
    apply RingHom.mem_ker.mpr
    change Ideal.Quotient.mk (ActualCartanFibreIdeal b)
      (MvPolynomial.map (actualCartanParameterEval b) (actualCartanUniversalEquation K)) = 0
    rw [actualCartanUniversalEquation_eval]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  exact fun a ha => RingHom.mem_ker.mp (h ha)

theorem actualCartanFibreSpecialization_mk (b : Vec K)
    (a : MvPolynomial (Fin 3) (ActualCartanParameterRing K)) :
    actualCartanFibreSpecialization b (Ideal.Quotient.mk (ActualCartanUniversalIdeal K) a) =
      Ideal.Quotient.mk (ActualCartanFibreIdeal b) (MvPolynomial.map (actualCartanParameterEval b) a) := rfl

theorem actualCartanFibreSpecialization_X (b : Vec K) (j : Fin 3) :
    actualCartanFibreSpecialization b (Ideal.Quotient.mk (ActualCartanUniversalIdeal K) (MvPolynomial.X j)) =
      Ideal.Quotient.mk (ActualCartanFibreIdeal b) (MvPolynomial.X j) := by
  rw [actualCartanFibreSpecialization_mk, MvPolynomial.map_X]

theorem actualCartanFibreSpecialization_scalar (b : Vec K) (a : ActualCartanParameterRing K) :
    actualCartanFibreSpecialization b (actualCartanUniversalScalar a) =
      actualCartanFibreScalar b (actualCartanParameterEval b a) := by
  change actualCartanFibreSpecialization b (Ideal.Quotient.mk (ActualCartanUniversalIdeal K) (MvPolynomial.C a)) = _
  rw [actualCartanFibreSpecialization_mk, MvPolynomial.map_C]
  rfl

#print axioms actualCartanFibreSpecialization_mk
#print axioms actualCartanFibreSpecialization_X
#print axioms actualCartanFibreSpecialization_scalar
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
