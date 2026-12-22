import D5GeoKMUniversalSixthActualWholeAmbientCut
import HROriginalKMFirstUPuSpecOpen

/-!
# The literal sixth chart of the second original graph in its actual ambient

Here the coefficient base is the literal original D(Pu) ambient from the
first-wire construction. The chart keeps that exact coefficient map and
all four marked ratios. Since the original dense graph map has the same
kernel, the comparison is a Spec-isomorphism over that original affine
ambient, not merely an isomorphism of affine schemes.
-/

open AlgebraicGeometry CategoryTheory

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthSpec

open HROriginalPuOpen

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance sixthAmbientCommRing : CommRing (FirstUSixthWholeAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := firstUProductOriginalPu K)

abbrev SixthKernel := RingHom.ker (firstUSixthWholeAmbientDenseRead K)
abbrev SixthClosureRing := FirstUSixthWholeAmbient K ⧸ SixthKernel K

private theorem sixthClosureRead_witness (a : FirstUSixthWholeAmbient K)
    (ha : a ∈ SixthKernel K) : firstUSixthWholeAmbientRead K a = 0 := by
  apply RingHom.mem_ker.mp
  rw [← firstUSixthWholeAmbientDense_kernel K]
  exact ha

def sixthClosureRead : SixthClosureRing K →+* OldUPrincipal K :=
  Ideal.Quotient.lift (SixthKernel K) (firstUSixthWholeAmbientRead K) (sixthClosureRead_witness K)

theorem sixthClosureRead_mk (a : FirstUSixthWholeAmbient K) :
    sixthClosureRead K (Ideal.Quotient.mk (SixthKernel K) a) = firstUSixthWholeAmbientRead K a := by
  simp only [sixthClosureRead, Ideal.Quotient.lift_mk]

private theorem sixthClosureRead_injective : Function.Injective (sixthClosureRead K) :=
  RingHom.lift_injective_of_ker_le_ideal (SixthKernel K) (f := firstUSixthWholeAmbientRead K)
    (sixthClosureRead_witness K) (firstUSixthWholeAmbientDense_kernel K).symm.le

private theorem sixthClosureRead_surjective : Function.Surjective (sixthClosureRead K) := by
  intro x
  obtain ⟨a, ha⟩ := firstUSixth_localized_wire_surjective K x
  refine ⟨Ideal.Quotient.mk (SixthKernel K) (MvPolynomial.C a), ?_⟩
  rw [sixthClosureRead_mk, firstUSixthWholeAmbientRead_C, ha]

def sixthRingIso : SixthClosureRing K ≃+* OldUPrincipal K :=
  RingEquiv.ofBijective (sixthClosureRead K)
    ⟨sixthClosureRead_injective K, sixthClosureRead_surjective K⟩

def sixthSpecIso : Spec (.of (OldUPrincipal K)) ≅ Spec (.of (SixthClosureRing K)) where
  hom := Spec.map (sixthRingIso K).toCommRingCatIso.hom
  inv := Spec.map (sixthRingIso K).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

def sixthClosureToAmbient :
    Spec (.of (SixthClosureRing K)) ⟶ Spec (.of (FirstUSixthWholeAmbient K)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (SixthKernel K)))

theorem sixthSpecIso_reads_original_ambient :
    (sixthSpecIso K).hom ≫ sixthClosureToAmbient K =
      Spec.map (CommRingCat.ofHom (firstUSixthWholeAmbientRead K)) := by
  have h : CommRingCat.ofHom (Ideal.Quotient.mk (SixthKernel K)) ≫
      (sixthRingIso K).toCommRingCatIso.hom = CommRingCat.ofHom (firstUSixthWholeAmbientRead K) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact sixthClosureRead_mk K a
  simp only [sixthSpecIso, sixthClosureToAmbient, ← Spec.map_comp, h]

def secondAmbientToOriginalPu :
    Spec (.of (FirstUSixthWholeAmbient K)) ⟶ Spec (.of (firstUProductOriginalPu K)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : firstUProductOriginalPu K →+* FirstUSixthWholeAmbient K))

theorem sixthSpecIso_reads_original_Pu :
    (sixthSpecIso K).hom ≫ sixthClosureToAmbient K ≫ secondAmbientToOriginalPu K =
      toOriginalPrincipalAmbient K := by
  rw [← Category.assoc, sixthSpecIso_reads_original_ambient]
  have h : CommRingCat.ofHom (MvPolynomial.C : firstUProductOriginalPu K →+* FirstUSixthWholeAmbient K) ≫
      CommRingCat.ofHom (firstUSixthWholeAmbientRead K) =
      CommRingCat.ofHom (firstUProductPuToSixth K) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact firstUSixthWholeAmbientRead_C K a
  simp only [secondAmbientToOriginalPu, toOriginalPrincipalAmbient, ← Spec.map_comp, h]

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthSpec

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthSpec

#print axioms sixthClosureRead_mk
#print axioms sixthSpecIso_reads_original_ambient
#print axioms sixthSpecIso_reads_original_Pu
