import HigherReconstruction.HR67OriginalIWCoverExtOneReducedProjection
import HigherReconstruction.D5GeoOddDual

/-! The finite-length reduction on the actual free cover of the same M.
The quotient-by-restriction presentation retains the R-linear
annihilator criterion of the marked syzygy quotient. This is the
right-hand coefficient module of IW 3.1, not the separate Ext¹(M,M)
on which IW 4.3 supplies absence of finite-length torsion. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity ResidueDual
universe u

private theorem coverExtOne_killed_iff {R X Y : Type u} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (e : X ≃ₗ[R] Y) (I : Ideal R) (x : X) :
    Matlis.Killed I (e x) ↔ Matlis.Killed I x := by
  constructor
  · intro hx c hc
    apply e.injective
    exact (e.map_smul c x).trans ((hx c hc).trans e.map_zero.symm)
  · intro hx c hc
    exact (e.map_smul c x).symm.trans ((congrArg (fun z : X => e z) (hx c hc)).trans e.map_zero)

variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
  {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
  (U : Frame F M) [Algebra K S] [Algebra K R] [Module K M]
  [IsScalarTower K R M] [IsScalarTower K S M] [IsScalarTower K S R]
  {B D : Type u} [Ring B] [Algebra K B] [Ring D] [Algebra K D] [Algebra (O K) D]
  [IsScalarTower K (O K) D] (φ : Stable R M ≃ₐ[K] B) (Q : Parameter K B D)
  [IsLocalRing R]

theorem nativeIWCoverExtOneReducedProjection_zero_iff
    (t : R) (ht : t ∈ IsLocalRing.maximalIdeal R)
    (time : Q.q (φ (algebraMap R (Stable R M) t)) = algebraMap (O K) D PowerSeries.X)
    (x : Through.HomCoker U.syz U.cover.i) :
    letI := reducedScalars φ Q
    (nativeIWCoverExtOneReducedProjection U φ Q).toFun x = 0 ↔
      ∃ j : ℕ, Matlis.Killed ((IsLocalRing.maximalIdeal R)^j) x := by
  letI := reducedScalars φ Q
  let E : Stable R U.syz ≃ₗ[R] Through.HomCoker U.syz U.cover.i :=
    nativeIWCoverExtOneSyzygyEquiv U
  let y : Stable R U.syz := E.symm.toEquiv.toFun x
  have hread : (nativeIWCoverExtOneReducedProjection U φ Q).toFun x =
      (U.dualQ φ Q).toRingHom.toFun y := by
    change (nativeIWDualQOverBase U φ Q).toRingHom.toFun y = _
    exact nativeIWDualQOverBase_apply U φ Q y
  rw [hread]
  refine (U.dualQ_kernel φ Q t ht time y).trans ?_
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, (coverExtOne_killed_iff E.symm ((IsLocalRing.maximalIdeal R)^j) x).mp hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, (coverExtOne_killed_iff E.symm ((IsLocalRing.maximalIdeal R)^j) x).mpr hj⟩

#print axioms nativeIWCoverExtOneReducedProjection_zero_iff
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
end
