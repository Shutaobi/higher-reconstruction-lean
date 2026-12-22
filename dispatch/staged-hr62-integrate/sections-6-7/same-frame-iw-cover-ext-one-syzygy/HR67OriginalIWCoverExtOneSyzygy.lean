import HigherReconstruction.D5GeoOddExt
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! On the original matrix-factorization cover of M, the Hom cokernel
with coefficients in its actual syzygy is the stable endomorphism module
of that syzygy. This is the Ext¹(M, ΩM) presentation used on the dual
side of IW 3.1, not the Ext¹(M, M) presentation for the other odd read.
The restriction and both quotient projections are the literal ones. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u

variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
  {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
  (U : Frame F M)

private def nativeIWCoverSyzygyToStable :
    Through.HomCoker U.syz U.cover.i →ₗ[R] Stable R U.syz :=
  (LinearMap.range (Through.restrict U.syz U.cover.i)).liftQ
    (Ideal.Quotient.mkₐ R (freeIdeal R U.syz)).toLinearMap (by
      intro a ha
      apply LinearMap.mem_ker.mpr
      change Ideal.Quotient.mk (freeIdeal R U.syz) a = 0
      exact (stable_zero a).mpr ((Through.via_end a).mp
        ((Through.range_iff U.cover U.dual.dual_left a).mp ha)))

private theorem nativeIWCoverSyzygyToStable_mk (a : Module.End R U.syz) :
    nativeIWCoverSyzygyToStable U ((LinearMap.range (Through.restrict U.syz U.cover.i)).mkQ a) =
      Ideal.Quotient.mk (freeIdeal R U.syz) a := rfl

private theorem nativeIWCoverSyzygyToStable_bijective :
    Function.Bijective (nativeIWCoverSyzygyToStable U) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨a, rfl⟩ := (LinearMap.range (Through.restrict U.syz U.cover.i)).mkQ_surjective z
    have ha : Ideal.Quotient.mk (freeIdeal R U.syz) a = 0 :=
      (nativeIWCoverSyzygyToStable_mk U a).symm.trans hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (Through.range_iff U.cover U.dual.dual_left a).mpr
      ((Through.via_end a).mpr ((stable_zero a).mp ha))
  · intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨(LinearMap.range (Through.restrict U.syz U.cover.i)).mkQ a,
      nativeIWCoverSyzygyToStable_mk U a⟩

def nativeIWCoverExtOneSyzygyEquiv :
    Stable R U.syz ≃ₗ[R] Through.HomCoker U.syz U.cover.i :=
  (LinearEquiv.ofBijective (nativeIWCoverSyzygyToStable U)
    (nativeIWCoverSyzygyToStable_bijective U)).symm

theorem nativeIWCoverExtOneSyzygyEquiv_mk (a : Module.End R U.syz) :
    nativeIWCoverExtOneSyzygyEquiv U (Ideal.Quotient.mk (freeIdeal R U.syz) a) =
      (LinearMap.range (Through.restrict U.syz U.cover.i)).mkQ a := by
  let E := LinearEquiv.ofBijective (nativeIWCoverSyzygyToStable U)
    (nativeIWCoverSyzygyToStable_bijective U)
  change E.symm (Ideal.Quotient.mk (freeIdeal R U.syz) a) = _
  apply E.injective
  rw [E.apply_symm_apply]
  exact (nativeIWCoverSyzygyToStable_mk U a).symm

#print axioms nativeIWCoverExtOneSyzygyEquiv
#print axioms nativeIWCoverExtOneSyzygyEquiv_mk
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
