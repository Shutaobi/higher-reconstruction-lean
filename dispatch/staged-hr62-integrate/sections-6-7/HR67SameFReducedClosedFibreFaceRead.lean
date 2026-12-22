import HigherReconstruction.HR67SameFClosedFibreFaceRead

/-! Reduction on the very same local closed-fibre charts.
The literal original section restriction sends the radical into the
radical. It descends on the same reduced quotients and commutes with the
already fixed ordinary face map and chart reduction reads. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (U W : X.Opens) (h : W ≤ U)

local instance nativeSameFReducedFaceChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

theorem nativeSameFReducedClosedFibreChart_isReduced :
    _root_.IsReduced (NativeSameFReducedClosedFibreChartRing f U) := by
  let J := nativeSameFClosedFibreChartIdeal f U
  change _root_.IsReduced (chartRing U ⧸ J.radical)
  constructor
  intro z hz
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨n, hn⟩ := hz
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_radical_of_pow_mem (m := n)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (map_pow (Ideal.Quotient.mk J.radical) x n).trans hn

theorem nativeSameFClosedFibreRadicalIdeal_face_le :
    ((nativeSameFClosedFibreChartIdeal f U).radical).map
        (X.presheaf.map (homOfLE h).op).hom ≤
      (nativeSameFClosedFibreChartIdeal f W).radical :=
  (Ideal.map_radical_le (I := nativeSameFClosedFibreChartIdeal f U)
      (X.presheaf.map (homOfLE h).op).hom).trans_eq
    (congrArg (fun J : Ideal (chartRing W) => J.radical)
      (nativeSameFClosedFibreResidueIdeal_restrict f U W h))

def nativeSameFReducedClosedFibreFaceRead :
    NativeSameFReducedClosedFibreChartRing f U →+*
      NativeSameFReducedClosedFibreChartRing f W := by
  let d : chartRing U →+* chartRing W := (X.presheaf.map (homOfLE h).op).hom
  refine Ideal.Quotient.lift (nativeSameFClosedFibreChartIdeal f U).radical
    ((Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W).radical).comp d) ?_
  intro x hx
  change Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W).radical (d x) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (nativeSameFClosedFibreRadicalIdeal_face_le f U W h (Ideal.mem_map_of_mem d hx))

theorem nativeSameFReducedClosedFibreFaceRead_mk (x : chartRing U) :
    nativeSameFReducedClosedFibreFaceRead f U W h (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W).radical
        ((X.presheaf.map (homOfLE h).op).hom x) :=
  rfl

theorem nativeSameFReducedClosedFibreFaceRead_reduction_square :
    (nativeSameFReducedClosedFibreFaceRead f U W h).comp
        (nativeSameFClosedFibreChartReductionRead f U) =
      (nativeSameFClosedFibreChartReductionRead f W).comp
        (nativeSameFClosedFibreFaceRead f U W h) := by
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

#print axioms nativeSameFReducedClosedFibreChart_isReduced
#print axioms nativeSameFClosedFibreRadicalIdeal_face_le
#print axioms nativeSameFReducedClosedFibreFaceRead_mk
#print axioms nativeSameFReducedClosedFibreFaceRead_reduction_square
end HigherReconstruction.D5ActualAffine
end
