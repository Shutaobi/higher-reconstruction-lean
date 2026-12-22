import HROriginalKMClosedWireOriginKernel
import HROriginalKMOriginalFieldFibreOverWire
import HROriginalKMPushoutQuotientKernel
import HROriginalKMPushoutSurjective

/-! The literal field fibre at the completed origin is the quotient
of the same old chart by the eight marked wire reads. The actual
old leg reads quotient representatives; there is no reduction.
This applies to every whole, pair, and multiple chart with its actual q. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedWireOrigin
open GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalKMPushoutQuotientKernel HROriginalKMPushoutSurjective
universe u
variable {K E : Type u} [Field K] [CharZero K] [CommRing E]
variable (c : K) (q : HROriginalWireBase.Surface K →+* E)
variable (i : K) (hi : i ^ 2 = -1)

abbrev originalClosedChartFibreIdeal := Ideal.map q (originalWireOriginIdeal K)

private theorem originalClosedChartFibre_isPushout_overWire :
    IsPushout (CommRingCat.ofHom (originalWireClosedScalar K c i hi)) (CommRingCat.ofHom q)
      (CommRingCat.ofHom (originalChartFieldFibre_scalar c q i hi (residue c)))
      (CommRingCat.ofHom (originalChartFieldFibre_oldWireRead c q i hi (residue c))) := by
  exact (originalChartFieldFibre_isPushout_overWire c q i hi (residue c)).flip

theorem originalClosedChartFibre_old_ker :
    RingHom.ker (originalChartFieldFibre_oldWireRead c q i hi (residue c)) =
      originalClosedChartFibreIdeal q := by
  have h := pushoutSurjectiveOld_kernel (originalClosedChartFibre_isPushout_overWire c q i hi)
    (originalWireClosedScalar_surjective K c i hi)
  exact h.trans (congrArg (Ideal.map q) (originalWireClosedScalar_ker K c i hi))

theorem originalClosedChartFibre_old_surjective :
    Function.Surjective (originalChartFieldFibre_oldWireRead c q i hi (residue c)) :=
  pushoutSurjectiveOld_surjective (originalClosedChartFibre_isPushout_overWire c q i hi)
    (originalWireClosedScalar_surjective K c i hi)

private def originalClosedChartFibre_quotientRead :
    E ⧸ originalClosedChartFibreIdeal q →+* originalChartFieldFibreRing c q i hi (residue c) :=
  Ideal.Quotient.lift _ (originalChartFieldFibre_oldWireRead c q i hi (residue c))
    (fun _ h => RingHom.mem_ker.mp ((originalClosedChartFibre_old_ker c q i hi).ge h))

def originalClosedChartFibre_quotientEquiv :
    E ⧸ originalClosedChartFibreIdeal q ≃+* originalChartFieldFibreRing c q i hi (residue c) :=
  RingEquiv.ofBijective (originalClosedChartFibre_quotientRead c q i hi)
    ⟨RingHom.lift_injective_of_ker_le_ideal (originalClosedChartFibreIdeal q)
      (fun _ h => RingHom.mem_ker.mp ((originalClosedChartFibre_old_ker c q i hi).ge h))
      (originalClosedChartFibre_old_ker c q i hi).le,
    fun x => by
      obtain ⟨y, hy⟩ := originalClosedChartFibre_old_surjective c q i hi x
      exact ⟨Ideal.Quotient.mk _ y, hy⟩⟩

theorem originalClosedChartFibre_quotientEquiv_mk (x : E) :
    originalClosedChartFibre_quotientEquiv c q i hi (Ideal.Quotient.mk _ x) =
      originalChartFieldFibre_oldWireRead c q i hi (residue c) x := rfl

#print axioms originalClosedChartFibre_old_ker
#print axioms originalClosedChartFibre_old_surjective
#print axioms originalClosedChartFibre_quotientEquiv_mk
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedWireOrigin
