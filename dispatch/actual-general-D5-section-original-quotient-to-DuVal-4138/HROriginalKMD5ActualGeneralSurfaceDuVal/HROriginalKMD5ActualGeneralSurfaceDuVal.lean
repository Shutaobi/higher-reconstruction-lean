import HROriginalKMD5GeneralSurfaceActualCut
import HigherReconstruction.D5GeoDetermined

/-! Actual transverse linear sections of the same completed contraction
target. The hyperplane ideal lives in Local.BaseRing c itself. Ring
comparisons preserve all original representatives and the K-structure.
BGM Theorem 2.1(a) is only used through the existing exact named
determinacy interface. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGeneralSurface
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K] (c a b d : K)

def actualD5GeneralSurfaceIdeal : Ideal (Local.BaseRing c) :=
  Ideal.span {Ideal.Quotient.mk (Local.equation c)
    (MvPowerSeries.X V.t - originalD5PlaneSlope a b d)}

abbrev ActualD5GeneralSurface := Local.BaseRing c ⧸ actualD5GeneralSurfaceIdeal c a b d

private theorem originalD5GeneralHyperplane_map_eq :
    Ideal.map (Ideal.Quotient.mk (Local.equation c)) (originalD5GeneralHyperplaneIdeal a b d) =
      actualD5GeneralSurfaceIdeal c a b d := by
  rw [originalD5GeneralHyperplaneIdeal, actualD5GeneralSurfaceIdeal, Ideal.map_span, Set.image_singleton]

private theorem generalSurfaceQuotEquivOfEq_read {R : Type u} [CommRing R] {I J : Ideal R}
    (h : I = J) (f : R) :
    Ideal.quotEquivOfEq h (Ideal.Quotient.mk I f) = Ideal.Quotient.mk J f := by
  cases h
  rfl

private def generalSurfaceCommuteQuotients :
    ActualD5GeneralSurface c a b d ≃+*
      (S K ⧸ originalD5GeneralHyperplaneIdeal a b d) ⧸
        Ideal.map (Ideal.Quotient.mk (originalD5GeneralHyperplaneIdeal a b d)) (Local.equation c) :=
  (Ideal.quotEquivOfEq (originalD5GeneralHyperplane_map_eq c a b d).symm).trans
    (DoubleQuot.quotQuotEquivComm (Local.equation c) (originalD5GeneralHyperplaneIdeal a b d))

private theorem generalSurfaceCommuteQuotients_read (f : S K) :
    generalSurfaceCommuteQuotients c a b d (Ideal.Quotient.mk (actualD5GeneralSurfaceIdeal c a b d)
        (Ideal.Quotient.mk (Local.equation c) f)) =
      DoubleQuot.quotQuotMk (originalD5GeneralHyperplaneIdeal a b d) (Local.equation c) f := by
  unfold generalSurfaceCommuteQuotients
  simp only [RingEquiv.trans_apply, generalSurfaceQuotEquivOfEq_read]
  exact DoubleQuot.quotQuotEquivComm_quotQuotMk (Local.equation c)
    (originalD5GeneralHyperplaneIdeal a b d) f

private theorem generalSurfaceEquation_mapped :
    Ideal.span {Surface.cut a b d (H_c c)} =
      Ideal.map (originalD5GeneralHyperplaneAmbientEquiv a b d).toRingEquiv.toRingHom
        (Ideal.map (Ideal.Quotient.mk (originalD5GeneralHyperplaneIdeal a b d))
          (Local.equation c)) := by
  rw [Local.equation, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  change Ideal.span {Surface.cut a b d (H_c c)} =
    Ideal.span {originalD5GeneralHyperplaneAmbientEquiv a b d
      (Ideal.Quotient.mk (originalD5GeneralHyperplaneIdeal a b d) (H_c c))}
  rw [originalD5GeneralHyperplaneAmbientEquiv_read]

def actualD5GeneralSurface_cut_equiv :
    ActualD5GeneralSurface c a b d ≃+* Surface.SurfaceQuot (Surface.cut a b d (H_c c)) :=
  (generalSurfaceCommuteQuotients c a b d).trans
    (Ideal.quotientEquiv _ _ (originalD5GeneralHyperplaneAmbientEquiv a b d).toRingEquiv
      (generalSurfaceEquation_mapped c a b d))

theorem actualD5GeneralSurface_cut_equiv_read (f : S K) :
    actualD5GeneralSurface_cut_equiv c a b d
        (Ideal.Quotient.mk (actualD5GeneralSurfaceIdeal c a b d)
          (Ideal.Quotient.mk (Local.equation c) f)) =
      Ideal.Quotient.mk (Ideal.span {Surface.cut a b d (H_c c)}) (Surface.cut a b d f) := by
  rw [actualD5GeneralSurface_cut_equiv, RingEquiv.trans_apply, generalSurfaceCommuteQuotients_read]
  unfold DoubleQuot.quotQuotMk
  rw [RingHom.comp_apply, Ideal.quotientEquiv_mk]
  exact congrArg (Ideal.Quotient.mk (Ideal.span {Surface.cut a b d (H_c c)}))
    (originalD5GeneralHyperplaneAmbientEquiv_read a b d f)

def actualD5GeneralSurface_cut_algEquiv :
    ActualD5GeneralSurface c a b d ≃ₐ[K] Surface.SurfaceQuot (Surface.cut a b d (H_c c)) where
  __ := actualD5GeneralSurface_cut_equiv c a b d
  commutes' k := by
    change actualD5GeneralSurface_cut_equiv c a b d
        (Ideal.Quotient.mk (actualD5GeneralSurfaceIdeal c a b d)
          (Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.C k))) =
      Ideal.Quotient.mk (Ideal.span {Surface.cut a b d (H_c c)}) (MvPowerSeries.C k)
    rw [actualD5GeneralSurface_cut_equiv_read]
    exact congrArg (Ideal.Quotient.mk (Ideal.span {Surface.cut a b d (H_c c)}))
      ((Surface.cut a b d).commutes k)

variable [CharZero K]

theorem actualD5GeneralSurface_is_D5 (bgm : Surface.BGM K) (closed : Surface.Closed K) :
    Nonempty (ActualD5GeneralSurface c a b d ≃ₐ[K] Surface.SurfaceQuot (Surface.surf : Chart.Ring3 K)) :=
  (Surface.cut_equiv bgm closed c a b d).map (fun e =>
    (actualD5GeneralSurface_cut_algEquiv c a b d).trans e)

#print axioms actualD5GeneralSurface_cut_equiv_read
#print axioms actualD5GeneralSurface_cut_algEquiv
#print axioms actualD5GeneralSurface_is_D5
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGeneralSurface
