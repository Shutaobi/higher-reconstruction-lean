import HigherReconstruction.HR67SameFReducedClosedFibreFaceRead
import HigherReconstruction.HR67SameFClosedFibreRadicalLocalization

/-! Localization descends through the literal reduced closed-fibre
quotient on the actual original face. The two quotient maps and
the reduced restriction are the already selected maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (U W : X.Opens) (h : W ≤ U)

local instance nativeSameFReducedFaceLocalizationChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

abbrev nativeSameFReducedClosedFibreQuotient :
    chartRing U →+* NativeSameFReducedClosedFibreChartRing f U :=
  Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U).radical

theorem nativeSameFReducedClosedFibreFaceRead_isLocalization
    (M : Submonoid (chartRing U))
    (localizes : @IsLocalization (chartRing U) _ M (chartRing W) _
      (X.presheaf.map (homOfLE h).op).hom.toAlgebra) :
    @IsLocalization (NativeSameFReducedClosedFibreChartRing f U) _
      (M.map (nativeSameFReducedClosedFibreQuotient f U)) (NativeSameFReducedClosedFibreChartRing f W) _
      (nativeSameFReducedClosedFibreFaceRead f U W h).toAlgebra := by
  let d : chartRing U →+* chartRing W := (X.presheaf.map (homOfLE h).op).hom
  let dQ := nativeSameFReducedClosedFibreFaceRead f U W h
  let qU := nativeSameFReducedClosedFibreQuotient f U
  let qW := nativeSameFReducedClosedFibreQuotient f W
  letI : Algebra (chartRing U) (chartRing W) := d.toAlgebra
  letI : IsLocalization M (chartRing W) := localizes
  letI : Algebra (NativeSameFReducedClosedFibreChartRing f U)
      (NativeSameFReducedClosedFibreChartRing f W) := dQ.toAlgebra
  have square : qW.comp d = dQ.comp qU :=
    RingHom.ext fun x => (nativeSameFReducedClosedFibreFaceRead_mk f U W h x).symm
  have kerU : RingHom.ker qU = (nativeSameFClosedFibreChartIdeal f U).radical := Ideal.mk_ker
  have kerW : RingHom.ker qW = (nativeSameFClosedFibreChartIdeal f W).radical := Ideal.mk_ker
  have kernel : RingHom.ker qW ≤ (RingHom.ker qU).map d := by
    rw [kerW, kerU]
    exact (nativeSameFClosedFibreRadicalIdeal_face_eq_of_isLocalization f U W h M localizes).ge
  have surjU : Function.Surjective qU := Ideal.Quotient.mk_surjective
  have surjW : Function.Surjective qW := Ideal.Quotient.mk_surjective
  change IsLocalization (M.map qU) (NativeSameFReducedClosedFibreChartRing f W)
  exact IsLocalization.of_surjective (M := M) (S := (chartRing W : Type u))
    qU surjU qW surjW square kernel

#print axioms nativeSameFReducedClosedFibreFaceRead_isLocalization
end HigherReconstruction.D5ActualAffine
end
