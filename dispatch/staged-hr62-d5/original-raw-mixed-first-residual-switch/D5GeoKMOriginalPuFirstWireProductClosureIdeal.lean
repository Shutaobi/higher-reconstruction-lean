import D5GeoKMMvPolynomialCoefficientKernel
import D5GeoKMUniversalOriginalRawUFrameOnPuCut

/-! The literal Pu ambient used for the sixth chart. Its coefficient
projection kills precisely the original first-wire ideal after Pu,
extended to the four residual polynomial variables. The remaining
graph ideal is the actual alternate cut; V is not inverted in the
source. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K]

local instance originalPuFirstWireFreeProductRing : CommRing (FirstUSixthWholeAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := firstUProductOriginalPu K)

theorem originalPuFirstWireProduct_projection_kernel :
    RingHom.ker (firstURawOnPuAmbientMap K) =
      Ideal.map (MvPolynomial.C : firstUProductOriginalPu K →+* FirstUSixthWholeAmbient K)
        ((firstUProdWireIdeal K).map (algebraMap (FirstUProduct K) (firstUProductOriginalPu K))) :=
  (ActualGraphCut.mvPolynomial_coefficient_kernel (Fin 4) (firstUProductPuToSixth K)).trans
    (congrArg (Ideal.map (MvPolynomial.C : firstUProductOriginalPu K →+* FirstUSixthWholeAmbient K))
      (firstUSixth_localized_wire_kernel K))

theorem originalPuFirstWireProduct_projection_surjective : Function.Surjective (firstURawOnPuAmbientMap K) :=
  MvPolynomial.map_surjective (firstUProductPuToSixth K) (firstUSixth_localized_wire_surjective K)

variable [CharZero K]

theorem originalPuFirstWireProduct_graph_comap (f : Fin 4 → Bool) :
    (RingHom.ker (sixthActualAlternateDenseRead K f)).comap (firstURawOnPuAmbientMap K) =
      RingHom.ker (firstURawOnPuDenseRead K f) :=
  RingHom.comap_ker (sixthActualAlternateDenseRead K f) (firstURawOnPuAmbientMap K)

theorem originalPuFirstWireProduct_graph_map (f : Fin 4 → Bool) :
    (RingHom.ker (firstURawOnPuDenseRead K f)).map (firstURawOnPuAmbientMap K) =
      RingHom.ker (sixthActualAlternateDenseRead K f) := by
  rw [← originalPuFirstWireProduct_graph_comap]
  exact Ideal.map_comap_of_surjective (firstURawOnPuAmbientMap K)
    (originalPuFirstWireProduct_projection_surjective K) _

#print axioms originalPuFirstWireProduct_projection_kernel
#print axioms originalPuFirstWireProduct_graph_comap
#print axioms originalPuFirstWireProduct_graph_map

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
