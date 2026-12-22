import D5GeoKMUniversalResidualAmbientGeneration
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# The five original second graph charts as actual spectra over original v

On each standard projective frame the graph closure is the quotient by
the kernel of the original dense ratio map. The quotient is identified
with the checked residual chart EAt. The identity over the original v
base, and over the original four-variable affine frame, records the
specified maps, not merely the abstract isomorphism type of the chart.
-/

open AlgebraicGeometry CategoryTheory

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalSecondPivotSpec

open W4Universal

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

abbrev PivotKernel (r : Fin 5) := RingHom.ker (ambientResidualActualGamma K r)
abbrev PivotClosureRing (r : Fin 5) := ResidualAmbient K ⧸ PivotKernel K r

def pivotClosureRead (r : Fin 5) : PivotClosureRing K r →+* EAt K r :=
  Ideal.Quotient.lift (PivotKernel K r) (ambientResidualRead K r) (fun a ha => by
    apply RingHom.mem_ker.mp
    rw [← ambientResidual_actual_dense_kernel K r]
    exact ha)

theorem pivotClosureRead_mk (r : Fin 5) (a : ResidualAmbient K) :
    pivotClosureRead K r (Ideal.Quotient.mk (PivotKernel K r) a) = ambientResidualRead K r a :=
  Ideal.Quotient.lift_mk _ _ _

private theorem pivotClosureRead_injective (r : Fin 5) :
    Function.Injective (pivotClosureRead K r) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [pivotClosureRead_mk] at hab
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change x - y ∈ RingHom.ker (ambientResidualActualGamma K r)
  rw [ambientResidual_actual_dense_kernel K r]
  apply RingHom.mem_ker.mpr
  rw [map_sub, hab, sub_self]

private theorem pivotClosureRead_surjective (r : Fin 5) :
    Function.Surjective (pivotClosureRead K r) := by
  intro x
  obtain ⟨a, ha⟩ := ambientResidual_surjective K r x
  exact ⟨Ideal.Quotient.mk (PivotKernel K r) a, (pivotClosureRead_mk K r a).trans ha⟩

def pivotRingIso (r : Fin 5) : PivotClosureRing K r ≃+* EAt K r :=
  RingEquiv.ofBijective (pivotClosureRead K r)
    ⟨pivotClosureRead_injective K r, pivotClosureRead_surjective K r⟩

def pivotSpecIso (r : Fin 5) : Spec (.of (EAt K r)) ≅ Spec (.of (PivotClosureRing K r)) where
  hom := Spec.map (pivotRingIso K r).toCommRingCatIso.hom
  inv := Spec.map (pivotRingIso K r).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

def pivotToV (r : Fin 5) : Spec (.of (EAt K r)) ⟶ Spec (.of (OldVChart K)) :=
  Spec.map (CommRingCat.ofHom (oldToResidual K r))

def ambientFrameToV : Spec (.of (ResidualAmbient K)) ⟶ Spec (.of (OldVChart K)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : OldVChart K →+* ResidualAmbient K))

def pivotClosureToAmbient (r : Fin 5) :
    Spec (.of (PivotClosureRing K r)) ⟶ Spec (.of (ResidualAmbient K)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (PivotKernel K r)))

theorem pivotSpecIso_reads_original_ambient (r : Fin 5) :
    (pivotSpecIso K r).hom ≫ pivotClosureToAmbient K r =
      Spec.map (CommRingCat.ofHom (ambientResidualRead K r)) := by
  have h : CommRingCat.ofHom (Ideal.Quotient.mk (PivotKernel K r)) ≫
      (pivotRingIso K r).toCommRingCatIso.hom = CommRingCat.ofHom (ambientResidualRead K r) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact pivotClosureRead_mk K r a
  simp only [pivotSpecIso, pivotClosureToAmbient, ← Spec.map_comp, h]

theorem pivotSpecIso_reads_original_v (r : Fin 5) :
    (pivotSpecIso K r).hom ≫ pivotClosureToAmbient K r ≫ ambientFrameToV K = pivotToV K r := by
  rw [← Category.assoc, pivotSpecIso_reads_original_ambient]
  have h : CommRingCat.ofHom (MvPolynomial.C : OldVChart K →+* ResidualAmbient K) ≫
      CommRingCat.ofHom (ambientResidualRead K r) = CommRingCat.ofHom (oldToResidual K r) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact ambientResidualRead_C K r a
  simp only [ambientFrameToV, pivotToV, ← Spec.map_comp, h]

theorem pivot_ring_reads_marked_coordinate (r : Fin 5) (j : Fin 4) :
    pivotRingIso K r (Ideal.Quotient.mk (PivotKernel K r) (MvPolynomial.X j)) =
      projectiveValueAt K r j :=
  (pivotClosureRead_mk K r _).trans (ambientResidualRead_X K r j)

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalSecondPivotSpec

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalSecondPivotSpec

#print axioms pivotSpecIso_reads_original_ambient
#print axioms pivotSpecIso_reads_original_v
#print axioms pivot_ring_reads_marked_coordinate
