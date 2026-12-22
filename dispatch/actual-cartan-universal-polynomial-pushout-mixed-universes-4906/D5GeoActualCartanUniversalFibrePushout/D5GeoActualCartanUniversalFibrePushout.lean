import D5GeoActualCartanUniversalFibreMaps
import D5GeoActualCartanMappedIdealPushout
import D5GeoKMOriginalMvPolynomialPushoutUniverses

/-! True fibre of the universal marked Cartan hypersurface, not just
an agreement of equations or rational points. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open HigherReconstruction.D5Contact.HROriginalMvPolynomialPushoutUniverses
open HigherReconstruction.D5Contact.HROriginalMappedIdealPushout
universe u
variable {K : Type u} [Field K]

theorem actualCartanUniversalPolynomial_isPushout (b : Vec K) :
    IsPushout
      (CommRingCat.ofHom (MvPolynomial.C : ActualCartanParameterRing K →+*
        MvPolynomial (Fin 3) (ActualCartanParameterRing K)))
      (CommRingCat.ofHom (actualCartanParameterEval b))
      (CommRingCat.ofHom (MvPolynomial.map (actualCartanParameterEval b) :
        MvPolynomial (Fin 3) (ActualCartanParameterRing K) →+* MvPolynomial (Fin 3) K))
      (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin 3) K)) := by
  have hbase : IsPushout
      (CommRingCat.ofHom (RingHom.id (ActualCartanParameterRing K)))
      (CommRingCat.ofHom (actualCartanParameterEval b))
      (CommRingCat.ofHom (actualCartanParameterEval b)) (CommRingCat.ofHom (RingHom.id K)) :=
    IsPushout.id_horiz (CommRingCat.ofHom (actualCartanParameterEval b))
  exact originalPolynomialPushout (R := ActualCartanParameterRing K) (A := ActualCartanParameterRing K)
    (B := K) (N := K) (f := RingHom.id (ActualCartanParameterRing K)) (g := actualCartanParameterEval b)
    (p := actualCartanParameterEval b) (m := RingHom.id K) (Fin 3) hbase

theorem actualCartanUniversalEquation_isPushout (b : Vec K) :
    IsPushout (CommRingCat.ofHom (Ideal.Quotient.mk (ActualCartanUniversalIdeal K)))
      (CommRingCat.ofHom (MvPolynomial.map (actualCartanParameterEval b) :
        MvPolynomial (Fin 3) (ActualCartanParameterRing K) →+* MvPolynomial (Fin 3) K))
      (CommRingCat.ofHom (actualCartanFibreSpecialization b))
      (CommRingCat.ofHom (Ideal.Quotient.mk (ActualCartanFibreIdeal b))) :=
  originalMappedIdealQuotient_isPushout _ _ _ _ (actualCartanUniversalIdeal_eval b)
    (RingHom.ext (actualCartanFibreSpecialization_mk b))

theorem actualCartanUniversalFibre_isPushout (b : Vec K) :
    IsPushout
      (CommRingCat.ofHom (actualCartanUniversalScalar : ActualCartanParameterRing K →+* ActualCartanUniversalRing K))
      (CommRingCat.ofHom (actualCartanParameterEval b))
      (CommRingCat.ofHom (actualCartanFibreSpecialization b)) (CommRingCat.ofHom (actualCartanFibreScalar b)) :=
  (actualCartanUniversalPolynomial_isPushout b).paste_horiz (actualCartanUniversalEquation_isPushout b)

#print axioms actualCartanUniversalPolynomial_isPushout
#print axioms actualCartanUniversalEquation_isPushout
#print axioms actualCartanUniversalFibre_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
