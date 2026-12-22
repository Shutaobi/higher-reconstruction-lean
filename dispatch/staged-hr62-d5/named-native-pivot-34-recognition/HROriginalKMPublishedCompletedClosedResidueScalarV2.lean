import HigherReconstruction.D5GeoStalk
import HROriginalKMPublishedCompletedResidueFibre
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! The completed coefficient read used by the actual closed fibre,
residue c : R_c → K, is the canonical residue field of the actual
maximal prime of this same completed target. No fibre is recalculated. -/
open AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

local instance originalCompletedResidueTarget_local : IsLocalRing (Local.BaseRing c) := by
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨maximal c, germ_maximal c, ?_⟩
  intro I hI
  apply hI.eq_of_le (germ_maximal c).1.1
  intro x hx
  by_contra hn
  have hNZ : residue c x ≠ 0 := by
    intro h
    apply hn
    rw [residue_max]
    exact RingHom.mem_ker.mpr h
  exact hI.1.1 (I.eq_top_of_isUnit_mem hx (unit_germ c hNZ))

def originalCompletedClosedResiduePoint : PrimeSpectrum (Local.BaseRing c) :=
  ⟨maximal c, (germ_maximal c).isPrime⟩

theorem originalCompletedClosedResiduePoint_actualMax :
    (originalCompletedClosedResiduePoint c).asIdeal = IsLocalRing.maximalIdeal (Local.BaseRing c) :=
  IsLocalRing.eq_maximalIdeal (germ_maximal c)

theorem originalCompletedClosedGroundRead_surjective : Function.Surjective (residue c) := by
  intro a
  obtain ⟨x, hx⟩ := residue_surjective c a
  exact ⟨morphism c x, hx⟩

theorem originalCompletedClosedGroundRead_kernel :
    RingHom.ker (residue c) = IsLocalRing.maximalIdeal (Local.BaseRing c) :=
  (residue_max c).symm.trans (originalCompletedClosedResiduePoint_actualMax c)

private theorem sameIdealQuotient_mk {R : Type u} [CommRing R] {I J : Ideal R} (h : I = J) (x : R) :
    Ideal.quotEquivOfEq h (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J x := by
  cases h
  rfl

private def originalCompletedGroundFromMaxQuotient :
    Local.BaseRing c ⧸ (originalCompletedClosedResiduePoint c).asIdeal ≃+* K :=
  (Ideal.quotEquivOfEq (residue_max c)).trans
    (RingHom.quotientKerEquivOfSurjective (originalCompletedClosedGroundRead_surjective c))

private theorem originalCompletedGroundFromMaxQuotient_mk (x : Local.BaseRing c) :
    originalCompletedGroundFromMaxQuotient c
      (Ideal.Quotient.mk (originalCompletedClosedResiduePoint c).asIdeal x) = residue c x := by
  have hmk : Ideal.quotEquivOfEq (residue_max c)
      (Ideal.Quotient.mk (originalCompletedClosedResiduePoint c).asIdeal x) =
      Ideal.Quotient.mk (RingHom.ker (residue c)) x :=
    sameIdealQuotient_mk (residue_max c) x
  unfold originalCompletedGroundFromMaxQuotient
  rw [RingEquiv.trans_apply]
  exact (congrArg (fun y => RingHom.quotientKerEquivOfSurjective
    (originalCompletedClosedGroundRead_surjective c) y) hmk).trans
    (RingHom.quotientKerEquivOfSurjective_apply_mk (originalCompletedClosedGroundRead_surjective c) x)

private def originalCompletedMaxQuotientToResidue :
    Local.BaseRing c ⧸ (originalCompletedClosedResiduePoint c).asIdeal ≃+*
      OriginalCompletedResidueField c (originalCompletedClosedResiduePoint c) := by
  let m := (originalCompletedClosedResiduePoint c).asIdeal
  letI : m.IsMaximal := germ_maximal c
  exact RingEquiv.ofBijective (algebraMap (Local.BaseRing c ⧸ m) m.ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField m)

def originalCompletedClosedResidueGroundEquiv :
    OriginalCompletedResidueField c (originalCompletedClosedResiduePoint c) ≃+* K :=
  (originalCompletedMaxQuotientToResidue c).symm.trans (originalCompletedGroundFromMaxQuotient c)

theorem originalCompletedClosedResidueGroundEquiv_read (x : Local.BaseRing c) :
    originalCompletedClosedResidueGroundEquiv c (originalCompletedResidueRead c
      (originalCompletedClosedResiduePoint c) x) = residue c x := by
  have hq : originalCompletedMaxQuotientToResidue c
      (Ideal.Quotient.mk (originalCompletedClosedResiduePoint c).asIdeal x) =
      originalCompletedResidueRead c (originalCompletedClosedResiduePoint c) x := rfl
  unfold originalCompletedClosedResidueGroundEquiv
  rw [RingEquiv.trans_apply, ← hq, RingEquiv.symm_apply_apply]
  exact originalCompletedGroundFromMaxQuotient_mk c x

theorem originalCompletedClosedResidueGroundEquiv_scalar :
    (originalCompletedClosedResidueGroundEquiv c).toRingHom.comp
      (originalCompletedResidueRead c (originalCompletedClosedResiduePoint c)) = residue c :=
  RingHom.ext (originalCompletedClosedResidueGroundEquiv_read c)

#print axioms originalCompletedClosedResiduePoint_actualMax
#print axioms originalCompletedClosedGroundRead_kernel
#print axioms originalCompletedClosedResidueGroundEquiv_read
#print axioms originalCompletedClosedResidueGroundEquiv_scalar
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
