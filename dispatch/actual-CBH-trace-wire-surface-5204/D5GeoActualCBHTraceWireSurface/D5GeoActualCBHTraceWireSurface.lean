import D5GeoActualCBHTraceEquationTransport
import D5GeoActualCartanWireSurfaceEquiv
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The transported equation has the same marked coordinate
ring as the independent original Wire surface. No claim is
made here about a spherical preprojective corner. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan

universe u
variable (K : Type u) [Field K] [CharZero K]

def originalCBHTraceLiteralIdeal : Ideal (MvPolynomial (Fin 3) (ActualCBHAffineTraceBase K)) :=
  Ideal.span {originalCBHTraceLiteralEquation K}

abbrev OriginalCBHTraceLiteralSurface :=
  MvPolynomial (Fin 3) (ActualCBHAffineTraceBase K) ⧸ originalCBHTraceLiteralIdeal K

def originalCBHTraceLiteralAmbientToKM :
    MvPolynomial (Fin 3) (ActualCBHAffineTraceBase K) ≃+*
      MvPolynomial (Fin 3) (ActualCartanParameterRing K) :=
  MvPolynomial.mapEquiv (Fin 3) (originalKMFullAffineMomentBaseAlgEquiv K).toRingEquiv

theorem originalCBHTraceLiteralIdeal_toKM :
    (originalCBHTraceLiteralIdeal K).map (originalCBHTraceLiteralAmbientToKM K).toRingHom =
      ActualCartanUniversalIdeal K := by
  unfold originalCBHTraceLiteralIdeal ActualCartanUniversalIdeal
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun h : MvPolynomial (Fin 3) (ActualCartanParameterRing K) => Ideal.span {h})
    (originalCBHTraceLiteralEquation_toKM K)

def originalCBHTraceLiteralSurfaceToKM : OriginalCBHTraceLiteralSurface K ≃+* ActualCartanUniversalRing K :=
  Ideal.quotientEquiv _ _ (originalCBHTraceLiteralAmbientToKM K)
    (originalCBHTraceLiteralIdeal_toKM K).symm

def originalCBHTraceLiteralSurfaceScalar : ActualCBHAffineTraceBase K →+* OriginalCBHTraceLiteralSurface K :=
  (Ideal.Quotient.mk (originalCBHTraceLiteralIdeal K)).comp MvPolynomial.C

theorem originalCBHTraceLiteralSurfaceToKM_scalar (a : ActualCBHAffineTraceBase K) :
    originalCBHTraceLiteralSurfaceToKM K (originalCBHTraceLiteralSurfaceScalar K a) =
      actualCartanUniversalScalar (originalCBHTraceToKMRead K a) := by
  rw [originalCBHTraceLiteralSurfaceScalar, RingHom.comp_apply,
    originalCBHTraceLiteralSurfaceToKM, Ideal.quotientEquiv_mk]
  exact congrArg (Ideal.Quotient.mk (ActualCartanUniversalIdeal K))
    (MvPolynomial.map_C (originalCBHTraceToKMRead K) a)

def originalCBHTraceLiteralSurfaceToWire (i : K) (hi : i ^ 2 = -1) :
    OriginalCBHTraceLiteralSurface K ≃+* HROriginalWireBase.Surface K :=
  (originalCBHTraceLiteralSurfaceToKM K).trans (actualWireCartanSurfaceEquiv K i hi).symm

theorem originalCBHTraceLiteralSurfaceToWire_scalar (i : K) (hi : i ^ 2 = -1)
    (a : ActualCBHAffineTraceBase K) :
    originalCBHTraceLiteralSurfaceToWire K i hi (originalCBHTraceLiteralSurfaceScalar K a) =
      originalBToSurface K (originalCBHTraceToKMRead K a) := by
  rw [originalCBHTraceLiteralSurfaceToWire, RingEquiv.trans_apply,
    originalCBHTraceLiteralSurfaceToKM_scalar, actualWireCartanSurfaceEquiv_symm_originalB]

theorem originalCBHTraceLiteralSurfaceToWire_moment (i : K) (hi : i ^ 2 = -1)
    (v : Option (Fin 5)) :
    originalCBHTraceLiteralSurfaceToWire K i hi
      (originalCBHTraceLiteralSurfaceScalar K (actualCBHTraceClass K (MvPolynomial.X v))) =
        originalBToSurface K (originalKMExtendedMoment K v) := by
  rw [originalCBHTraceLiteralSurfaceToWire_scalar]
  exact congrArg (originalBToSurface K) (originalKMFullAffineMomentBaseAlgEquiv_reads K v)

#print axioms originalCBHTraceLiteralIdeal_toKM
#print axioms originalCBHTraceLiteralSurfaceToKM_scalar
#print axioms originalCBHTraceLiteralSurfaceToWire_scalar
#print axioms originalCBHTraceLiteralSurfaceToWire_moment
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
