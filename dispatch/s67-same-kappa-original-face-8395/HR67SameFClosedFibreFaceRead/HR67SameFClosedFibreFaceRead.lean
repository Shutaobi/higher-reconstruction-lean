import HigherReconstruction.HR67SameFClosedFibreAffineChartReduction
import HigherReconstruction.HR67SameFClosedFibreResidueOverlap

/-! The actual original face restriction descends on the same
ordinary closed-point chart quotients and reads the same residue
map. The only compatibility is proved from the original scalar
naturality and the equality of the extended closed-point ideals. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (U W : X.Opens) (h : W ≤ U)

def nativeSameFClosedFibreFaceRead :
    NativeSameFClosedFibreChartRing f U →+* NativeSameFClosedFibreChartRing f W := by
  let d : chartRing U →+* chartRing W := (X.presheaf.map (homOfLE h).op).hom
  have hI : (nativeSameFClosedFibreChartIdeal f U).map d =
      nativeSameFClosedFibreChartIdeal f W := nativeSameFClosedFibreResidueIdeal_restrict f U W h
  refine Ideal.Quotient.lift (nativeSameFClosedFibreChartIdeal f U)
    ((Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W)).comp d) ?_
  intro x hx
  have hx' : d x ∈ (nativeSameFClosedFibreChartIdeal f U).map d := Ideal.mem_map_of_mem d hx
  change Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W) (d x) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ hx')

theorem nativeSameFClosedFibreFaceRead_mk (x : chartRing U) :
    nativeSameFClosedFibreFaceRead f U W h (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W)
        ((X.presheaf.map (homOfLE h).op).hom x) :=
  rfl

theorem nativeSameFClosedFibreFaceRead_residue :
    (nativeSameFClosedFibreFaceRead f U W h).comp (nativeSameFClosedFibreChartResidueRead f U) =
      nativeSameFClosedFibreChartResidueRead f W := by
  apply RingHom.ext
  intro z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W)
      ((X.presheaf.map (homOfLE h).op).hom (nativeSameFClosedFibreChartScalar f U r)) =
    Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W) (nativeSameFClosedFibreChartScalar f W r)
  exact congrArg (fun t : chartRing W => Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W) t)
    (nativeActualOpenBaseScalar_face (nativeActualContractionGammaHom f) U W h r)

#print axioms nativeSameFClosedFibreFaceRead
#print axioms nativeSameFClosedFibreFaceRead_mk
#print axioms nativeSameFClosedFibreFaceRead_residue
end HigherReconstruction.D5ActualAffine
end
