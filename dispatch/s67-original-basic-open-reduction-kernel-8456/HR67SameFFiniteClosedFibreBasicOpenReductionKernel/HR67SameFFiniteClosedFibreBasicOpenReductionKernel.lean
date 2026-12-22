import HigherReconstruction.HR67SameFReducedClosedFibreFaceRead
import HigherReconstruction.HR67SameFFiniteClosedFibreBasicOpenRadical

/-! The kernel of the actual chart reduction is the image of the
radical ideal in the ordinary chart quotient. On the original finite
chart's basic cut, the ordinary face carries this kernel to the new
one, using the literal representative read and the actual radical
ideal localization equality. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (U W : X.Opens) (h : W ≤ U)

local instance nativeSameFReductionKernelChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

theorem nativeSameFClosedFibreChartReductionRead_ker :
    RingHom.ker (nativeSameFClosedFibreChartReductionRead f U) =
      (nativeSameFClosedFibreChartIdeal f U).radical.map
        (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U)) := by
  apply Ideal.ext
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [RingHom.mem_ker, nativeSameFClosedFibreChartReductionRead_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact (Ideal.mem_quotient_iff_mem (Ideal.le_radical :
    nativeSameFClosedFibreChartIdeal f U ≤ (nativeSameFClosedFibreChartIdeal f U).radical)).symm

theorem nativeSameFClosedFibreReductionFace_map_ker
    (hrad : (nativeSameFClosedFibreChartIdeal f U).radical.map
        (X.presheaf.map (homOfLE h).op).hom =
      (nativeSameFClosedFibreChartIdeal f W).radical) :
    (RingHom.ker (nativeSameFClosedFibreChartReductionRead f U)).map
        (nativeSameFClosedFibreFaceRead f U W h) =
      RingHom.ker (nativeSameFClosedFibreChartReductionRead f W) := by
  let d : chartRing U →+* chartRing W := (X.presheaf.map (homOfLE h).op).hom
  let dQ := nativeSameFClosedFibreFaceRead f U W h
  let qU := Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U)
  let qW := Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W)
  have square : dQ.comp qU = qW.comp d :=
    RingHom.ext fun x => nativeSameFClosedFibreFaceRead_mk f U W h x
  change (RingHom.ker (nativeSameFClosedFibreChartReductionRead f U)).map dQ =
    RingHom.ker (nativeSameFClosedFibreChartReductionRead f W)
  calc
    _ = (nativeSameFClosedFibreChartIdeal f U).radical.map (dQ.comp qU) := by
      rw [nativeSameFClosedFibreChartReductionRead_ker, Ideal.map_map]
    _ = ((nativeSameFClosedFibreChartIdeal f U).radical.map d).map qW := by
      rw [square, Ideal.map_map]
    _ = _ := by
      rw [show (nativeSameFClosedFibreChartIdeal f U).radical.map d =
        (nativeSameFClosedFibreChartIdeal f W).radical from hrad,
        nativeSameFClosedFibreChartReductionRead_ker]

omit U W h in
theorem nativeSameFFiniteClosedFibreBasicOpenReduction_map_ker [CompactSpace X]
    (i : Fin (nativeSameFFiniteAffineSize X)) (a : nativeSameFFiniteAffineRing X i) :
    let j := nativeSameFFiniteAffineOldIncl X i
    letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
    let U := j.opensRange
    let W := nativeActualChartBasicOpen j a
    let h := nativeActualChartBasicOpen_le j a
    (RingHom.ker (nativeSameFClosedFibreChartReductionRead f U)).map
        (nativeSameFClosedFibreFaceRead f U W h) =
      RingHom.ker (nativeSameFClosedFibreChartReductionRead f W) := by
  let j := nativeSameFFiniteAffineOldIncl X i
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
  let U := j.opensRange
  let W := nativeActualChartBasicOpen j a
  let h : W ≤ U := nativeActualChartBasicOpen_le j a
  exact nativeSameFClosedFibreReductionFace_map_ker f U W h
    (nativeSameFFiniteClosedFibreRadicalIdeal_basicOpen_eq f i a)

#print axioms nativeSameFClosedFibreChartReductionRead_ker
#print axioms nativeSameFClosedFibreReductionFace_map_ker
#print axioms nativeSameFFiniteClosedFibreBasicOpenReduction_map_ker
end HigherReconstruction.D5ActualAffine
end
