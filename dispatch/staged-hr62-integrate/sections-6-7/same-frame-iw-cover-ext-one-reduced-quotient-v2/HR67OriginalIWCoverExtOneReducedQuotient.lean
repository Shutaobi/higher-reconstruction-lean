import HigherReconstruction.HR67OriginalIWCoverExtOneReducedKernel

/-! The actual quotient of the original Hom cokernel by its maximal-ideal
power torsion. This is the very D in the supplied reduction and is
identified by the same q_C on each representative. It does not supply
the separate natural Auslander–Reiten isomorphism. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity ResidueDual
universe u

private def iwCoverQuotientOfKernel {R X Y : Type u} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (J : Submodule R X) (q : X →ₗ[R] Y) (hJ : LinearMap.ker q = J)
    (onto : Function.Surjective q) : (X ⧸ J) ≃ₗ[R] Y := by
  let qbar : (X ⧸ J) →ₗ[R] Y := J.liftQ q (le_of_eq hJ.symm)
  have hread (x : X) : qbar (J.mkQ x) = q x := rfl
  have hb : Function.Bijective qbar := by
    constructor
    · apply (injective_iff_map_eq_zero qbar).mpr
      intro z hz
      obtain ⟨x, rfl⟩ := J.mkQ_surjective z
      have hq : q x = 0 := (hread x).symm.trans hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hJ]
      exact LinearMap.mem_ker.mpr hq
    · intro y
      obtain ⟨x, hx⟩ := onto y
      exact ⟨J.mkQ x, (hread x).trans hx⟩
  exact LinearEquiv.ofBijective qbar hb

private theorem iwCoverQuotientOfKernel_mk {R X Y : Type u} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (J : Submodule R X) (q : X →ₗ[R] Y) (hJ : LinearMap.ker q = J)
    (onto : Function.Surjective q) (x : X) :
    (iwCoverQuotientOfKernel J q hJ onto).toEquiv.toFun (J.mkQ x) = q x := rfl

variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
  {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
  (U : Frame F M) [Algebra K S] [Algebra K R] [Module K M]
  [IsScalarTower K R M] [IsScalarTower K S M] [IsScalarTower K S R]
  {B D : Type u} [Ring B] [Algebra K B] [Ring D] [Algebra K D] [Algebra (O K) D]
  [IsScalarTower K (O K) D] (φ : Stable R M ≃ₐ[K] B) (Q : Parameter K B D)
  [IsLocalRing R]

abbrev nativeIWCoverExtOneTorsionSubmodule : Submodule R (Through.HomCoker U.syz U.cover.i) :=
  ⨆ j, Matlis.layer (IsLocalRing.maximalIdeal R) (Through.HomCoker U.syz U.cover.i) j

variable (t : R) (ht : t ∈ IsLocalRing.maximalIdeal R)
  (time : Q.q (φ (algebraMap R (Stable R M) t)) = algebraMap (O K) D PowerSeries.X)

include t ht time in
theorem nativeIWCoverExtOneReducedProjection_ker :
    letI := reducedScalars φ Q
    LinearMap.ker (nativeIWCoverExtOneReducedProjection U φ Q) =
      nativeIWCoverExtOneTorsionSubmodule U := by
  letI := reducedScalars φ Q
  let C := Through.HomCoker U.syz U.cover.i
  let p : C →ₗ[R] D := nativeIWCoverExtOneReducedProjection U φ Q
  let L := Matlis.layer (IsLocalRing.maximalIdeal R) C
  change LinearMap.ker p = ⨆ j, L j
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨j, hj⟩ := (nativeIWCoverExtOneReducedProjection_zero_iff U φ Q t ht time x).mp
      (LinearMap.mem_ker.mp hx)
    exact (le_iSup L j) (show x ∈ L j from hj)
  · refine iSup_le fun j x hx => LinearMap.mem_ker.mpr ?_
    exact (nativeIWCoverExtOneReducedProjection_zero_iff U φ Q t ht time x).mpr ⟨j, hx⟩

include t ht time in
def nativeIWCoverExtOneReducedEquiv :
    letI := reducedScalars φ Q
    ((Through.HomCoker U.syz U.cover.i) ⧸ nativeIWCoverExtOneTorsionSubmodule U) ≃ₗ[R] D := by
  letI := reducedScalars φ Q
  exact iwCoverQuotientOfKernel (nativeIWCoverExtOneTorsionSubmodule U)
    (nativeIWCoverExtOneReducedProjection U φ Q)
    (nativeIWCoverExtOneReducedProjection_ker U φ Q t ht time)
    (nativeIWCoverExtOneReducedProjection_surjective U φ Q)

theorem nativeIWCoverExtOneReducedEquiv_mk (x : Through.HomCoker U.syz U.cover.i) :
    letI := reducedScalars φ Q
    (nativeIWCoverExtOneReducedEquiv U φ Q t ht time).toEquiv.toFun
      ((nativeIWCoverExtOneTorsionSubmodule U).mkQ x) =
      (nativeIWCoverExtOneReducedProjection U φ Q).toFun x :=
  iwCoverQuotientOfKernel_mk (nativeIWCoverExtOneTorsionSubmodule U)
    (nativeIWCoverExtOneReducedProjection U φ Q)
    (nativeIWCoverExtOneReducedProjection_ker U φ Q t ht time)
    (nativeIWCoverExtOneReducedProjection_surjective U φ Q) x

#print axioms nativeIWCoverExtOneReducedProjection_ker
#print axioms nativeIWCoverExtOneReducedEquiv_mk
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
end
