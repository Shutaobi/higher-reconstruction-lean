import D5GeoKMUniversalFirstActualULocalizedWireKernel
import D5GeoKMUniversalSixthActualGraphKernel

/-!
Use the actual four regular sixth-chart readings but retain the
*original first affine projective ambient base* on D(P_u) as the
coefficient ring. The composite second graph has the same kernel
before and after restriction to the genuine reciprocal V-open. The
later identification with the old marked residual four projective
coordinates is a separate comparison, not an assumption here.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev FirstUSixthWholeAmbient := MvPolynomial (Fin 4) (firstUProductOriginalPu K)

def firstUSixthWholeAmbientRead : FirstUSixthWholeAmbient K →+* OldUPrincipal K :=
  MvPolynomial.eval₂Hom (firstUProductPuToSixth K) (universalSixthGraphRatio K)

theorem firstUSixthWholeAmbientRead_C (a : firstUProductOriginalPu K) :
    firstUSixthWholeAmbientRead K (MvPolynomial.C a) = firstUProductPuToSixth K a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem firstUSixthWholeAmbientRead_X (j : Fin 4) :
    firstUSixthWholeAmbientRead K (MvPolynomial.X j) = universalSixthGraphRatio K j :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem firstUSixthWholeAmbient_factor :
    firstUSixthWholeAmbientRead K =
      (universalSixthGraphRead K).comp (MvPolynomial.map (firstUProductPuToSixth K)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change firstUSixthWholeAmbientRead K (MvPolynomial.C a) =
      universalSixthGraphRead K (MvPolynomial.map (firstUProductPuToSixth K) (MvPolynomial.C a))
    rw [firstUSixthWholeAmbientRead_C, MvPolynomial.map_C, universalSixthGraphRead_C]
  · intro j
    change firstUSixthWholeAmbientRead K (MvPolynomial.X j) =
      universalSixthGraphRead K (MvPolynomial.map (firstUProductPuToSixth K) (MvPolynomial.X j))
    rw [firstUSixthWholeAmbientRead_X, MvPolynomial.map_X, universalSixthGraphRead_X]

private theorem firstUSixthWholeAmbientRead_surjective :
    Function.Surjective (firstUSixthWholeAmbientRead K) := by
  intro x
  obtain ⟨a, ha⟩ := firstUSixth_localized_wire_surjective K x
  exact ⟨MvPolynomial.C a, (firstUSixthWholeAmbientRead_C K a).trans ha⟩

def firstUSixthWholeAmbientDenseRead : FirstUSixthWholeAmbient K →+* OldUPrincipalV K :=
  (oldUPrincipalVRead K).comp (firstUSixthWholeAmbientRead K)

/-- The original ambient coefficients and all four actual ratios are
retained; the schematic graph kernel does not acquire extra equations
on restriction to D(V). -/
theorem firstUSixthWholeAmbientDense_kernel :
    RingHom.ker (firstUSixthWholeAmbientDenseRead K) = RingHom.ker (firstUSixthWholeAmbientRead K) := by
  ext x
  simp only [RingHom.mem_ker, firstUSixthWholeAmbientDenseRead, RingHom.comp_apply]
  constructor
  · intro hx
    apply oldUPrincipalVRead_injective K
    rwa [map_zero]
  · intro hx
    rw [hx, map_zero]

private def awayGraphEquiv {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (hf : Function.Surjective f)
    (h : RingHom.ker (g.comp f) = RingHom.ker f) :
    A ⧸ RingHom.ker (g.comp f) ≃+* B :=
  (Ideal.quotEquivOfEq h).trans (f.quotientKerEquivOfSurjective hf)

local instance wholeAmbientCommRing : CommRing (FirstUSixthWholeAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := firstUProductOriginalPu K)

/-- The inferred source is the quotient by the same whole ambient
kernel in the specified original sixth frame. -/
def firstUSixthWholeAmbientClosureEquiv :=
  awayGraphEquiv (A := FirstUSixthWholeAmbient K) (B := OldUPrincipal K) (C := OldUPrincipalV K)
    (firstUSixthWholeAmbientRead K) (oldUPrincipalVRead K)
    (firstUSixthWholeAmbientRead_surjective K) (firstUSixthWholeAmbientDense_kernel K)

#print axioms firstUSixthWholeAmbientRead_C
#print axioms firstUSixthWholeAmbientRead_X
#print axioms firstUSixthWholeAmbient_factor
#print axioms firstUSixthWholeAmbientDense_kernel
#print axioms firstUSixthWholeAmbientClosureEquiv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
