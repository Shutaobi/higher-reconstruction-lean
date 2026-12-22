import D5GeoActualCartanWireRawEquiv
import D5GeoActualCartanUniversalFibreMaps

/-! The independent original Wire contraction target is the same
universal Cartan quotient over the same Cartan polynomial base. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K]

theorem actualWireCartanEquationIdeal (i : K) (hi : i^2 = -1) :
    (HROriginalWireBase.EquationIdeal K).map (actualWireCartanRawEquiv K i hi).toRingHom =
      ActualCartanUniversalIdeal K := by
  change (HROriginalWireBase.EquationIdeal K).map (wireCartanRaw K i) = _
  unfold HROriginalWireBase.EquationIdeal ActualCartanUniversalIdeal
  rw [Ideal.map_span, Set.image_singleton, wireCartanRaw_equation K i hi, Ideal.span_singleton_neg]

def actualWireCartanSurfaceEquiv (i : K) (hi : i^2 = -1) :
    HROriginalWireBase.Surface K ≃+* ActualCartanUniversalRing K :=
  Ideal.quotientEquiv _ _ (actualWireCartanRawEquiv K i hi) (actualWireCartanEquationIdeal K i hi).symm

theorem actualWireCartanSurfaceEquiv_mk (i : K) (hi : i^2 = -1) (a : HROriginalWireBase.Raw K) :
    actualWireCartanSurfaceEquiv K i hi (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) a) =
      Ideal.Quotient.mk (ActualCartanUniversalIdeal K) (wireCartanRaw K i a) := rfl

theorem actualWireCartanSurfaceEquiv_symm_mk (i : K) (hi : i^2 = -1) (a : CartanAmbient K) :
    (actualWireCartanSurfaceEquiv K i hi).symm (Ideal.Quotient.mk (ActualCartanUniversalIdeal K) a) =
      Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) (cartanWireRaw K i a) := rfl

theorem actualWireCartanSurfaceEquiv_originalB (i : K) (hi : i^2 = -1) (a : ActualCartanParameterRing K) :
    actualWireCartanSurfaceEquiv K i hi (originalBToSurface K a) = actualCartanUniversalScalar a := by
  change actualWireCartanSurfaceEquiv K i hi
    (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) (originalBToSurfaceRaw K a)) = _
  rw [actualWireCartanSurfaceEquiv_mk]
  exact congrArg (Ideal.Quotient.mk (ActualCartanUniversalIdeal K))
    (DFunLike.congr_fun (wireCartanRaw_originalB K i) a)

theorem actualWireCartanSurfaceEquiv_symm_originalB (i : K) (hi : i^2 = -1) (a : ActualCartanParameterRing K) :
    (actualWireCartanSurfaceEquiv K i hi).symm (actualCartanUniversalScalar a) = originalBToSurface K a := by
  rw [← actualWireCartanSurfaceEquiv_originalB K i hi a, RingEquiv.symm_apply_apply]

#print axioms actualWireCartanEquationIdeal
#print axioms actualWireCartanSurfaceEquiv_mk
#print axioms actualWireCartanSurfaceEquiv_symm_mk
#print axioms actualWireCartanSurfaceEquiv_originalB
#print axioms actualWireCartanSurfaceEquiv_symm_originalB
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
