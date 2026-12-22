import D5GeoActualCartanFibreClosedResidue
import Mathlib.RingTheory.FiniteType

/-! Finite type and Noetherianity of the literal Cartan hypersurface,
and the exact scalar of the residue field in the closed-point input. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u
variable {K : Type u} [Field K]

def actualCartanFibreScalar (b : Vec K) : K →+* ActualCartanFibreRing b :=
  (Ideal.Quotient.mk (ActualCartanFibreIdeal b)).comp MvPolynomial.C

theorem actualCartanFibreScalar_eq_algebraMap (b : Vec K) :
    actualCartanFibreScalar b = algebraMap K (ActualCartanFibreRing b) := rfl

theorem actualCartanFibreScalar_finiteType (b : Vec K) :
    (actualCartanFibreScalar b).FiniteType := by
  rw [actualCartanFibreScalar_eq_algebraMap]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem actualCartanFibreRing_noetherian (b : Vec K) :
    IsNoetherianRing (ActualCartanFibreRing b) :=
  Algebra.FiniteType.isNoetherianRing K (ActualCartanFibreRing b)

theorem actualCartanFibreClosedResidue_of_algEquiv (b : Vec K) (p : Ideal (ActualCartanFibreRing b))
    (e : (ActualCartanFibreRing b ⧸ p) ≃ₐ[K] K) : ActualCartanClosedResidue b p := by
  refine ⟨e.toRingEquiv, ?_⟩
  intro a
  change e (algebraMap K (ActualCartanFibreRing b ⧸ p) a) = a
  simp

#print axioms actualCartanFibreScalar_eq_algebraMap
#print axioms actualCartanFibreScalar_finiteType
#print axioms actualCartanFibreRing_noetherian
#print axioms actualCartanFibreClosedResidue_of_algEquiv
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
