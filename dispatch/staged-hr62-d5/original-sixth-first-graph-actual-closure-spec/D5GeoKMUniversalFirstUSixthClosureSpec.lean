import D5GeoKMUniversalFirstActualULocalizedWireKernel
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
On the literal first u=1 ambient principal open D(P_u), the closure of
the actual first graph on D(A) is defined by the kernel of its map to
the genuine D(A) ring. The quotient is now identified with the actual
sixth base ring, including its morphism to that same affine ambient.
This is not the global second projective graph or the completed X_c.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open AlgebraicGeometry CategoryTheory
universe u
variable (K : Type u) [Field K] [CharZero K]

def firstUSixthAOpenClosureIdeal : Ideal (firstUProductOriginalPu K) :=
  RingHom.ker ((oldUPrincipalARead K).comp (firstUProductPuToSixth K))

abbrev FirstUSixthAOpenClosure := firstUProductOriginalPu K ⧸ firstUSixthAOpenClosureIdeal K

private theorem firstUSixthAOpenClosure_eq_ker :
    firstUSixthAOpenClosureIdeal K = RingHom.ker (firstUProductPuToSixth K) :=
  firstUSixth_actualA_kernel K

def firstUSixthAOpenClosureRead : FirstUSixthAOpenClosure K →+* OldUPrincipal K :=
  Ideal.Quotient.lift (firstUSixthAOpenClosureIdeal K) (firstUProductPuToSixth K)
    (fun x hx => by
      have hh : x ∈ RingHom.ker (firstUProductPuToSixth K) :=
        (firstUSixthAOpenClosure_eq_ker K) ▸ hx
      exact RingHom.mem_ker.mp hh)

theorem firstUSixthAOpenClosureRead_mk (x : firstUProductOriginalPu K) :
    firstUSixthAOpenClosureRead K (Ideal.Quotient.mk (firstUSixthAOpenClosureIdeal K) x) =
      firstUProductPuToSixth K x :=
  Ideal.Quotient.lift_mk _ _ _

private theorem firstUSixthAOpenClosureRead_injective :
    Function.Injective (firstUSixthAOpenClosureRead K) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [firstUSixthAOpenClosure_eq_ker]
  apply RingHom.mem_ker.mpr
  simp only [firstUSixthAOpenClosureRead_mk] at hxy
  rw [map_sub, hxy, sub_self]

private theorem firstUSixthAOpenClosureRead_surjective :
    Function.Surjective (firstUSixthAOpenClosureRead K) := by
  intro z
  obtain ⟨a, ha⟩ := firstUSixth_localized_wire_surjective K z
  exact ⟨Ideal.Quotient.mk _ a, (firstUSixthAOpenClosureRead_mk K a).trans ha⟩

/-- Actual scheme-theoretic closure ring, with its quotient-map values. -/
def firstUSixthOriginalClosureEquiv : FirstUSixthAOpenClosure K ≃+* OldUPrincipal K :=
  RingEquiv.ofBijective (firstUSixthAOpenClosureRead K)
    ⟨firstUSixthAOpenClosureRead_injective K, firstUSixthAOpenClosureRead_surjective K⟩

def firstUSixthOriginalClosureIso :
    Spec (.of (OldUPrincipal K)) ≅ Spec (.of (FirstUSixthAOpenClosure K)) where
  hom := Spec.map (firstUSixthOriginalClosureEquiv K).toCommRingCatIso.hom
  inv := Spec.map (firstUSixthOriginalClosureEquiv K).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

/-- The isomorphism is over the actual first u=1 ambient D(P_u). -/
theorem firstUSixthOriginalClosure_over_ambient :
    (firstUSixthOriginalClosureIso K).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (firstUSixthAOpenClosureIdeal K))) =
      Spec.map (CommRingCat.ofHom (firstUProductPuToSixth K)) := by
  have h : CommRingCat.ofHom (Ideal.Quotient.mk (firstUSixthAOpenClosureIdeal K)) ≫
      (firstUSixthOriginalClosureEquiv K).toCommRingCatIso.hom =
        CommRingCat.ofHom (firstUProductPuToSixth K) := by
    ext a
    exact firstUSixthAOpenClosureRead_mk K a
  change Spec.map (firstUSixthOriginalClosureEquiv K).toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (firstUSixthAOpenClosureIdeal K))) = _
  rw [← Spec.map_comp, h]

#print axioms firstUSixthAOpenClosureRead_mk
#print axioms firstUSixthOriginalClosureEquiv
#print axioms firstUSixthOriginalClosureIso
#print axioms firstUSixthOriginalClosure_over_ambient

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
