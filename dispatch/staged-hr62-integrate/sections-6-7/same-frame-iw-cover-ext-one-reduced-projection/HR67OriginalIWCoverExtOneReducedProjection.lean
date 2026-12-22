import HigherReconstruction.HR67OriginalIWCoverExtOneSyzygy
import HigherReconstruction.HR67OriginalIWDualQOverBase

/-! The actual quotient from the Ext¹(M, ΩM) cover presentation to the
reduced coefficient module of IW duality. This is a map of R-modules
for the original marked quotient, not a choice of an isomorphic D. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity ResidueDual
universe u

variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
  {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
  (U : Frame F M) [Algebra K S] [Algebra K R] [Module K M]
  [IsScalarTower K R M] [IsScalarTower K S M] [IsScalarTower K S R]
  {B D : Type u} [Ring B] [Algebra K B] [Ring D] [Algebra K D] [Algebra (O K) D]
  [IsScalarTower K (O K) D] (φ : Stable R M ≃ₐ[K] B) (Q : Parameter K B D)

def nativeIWCoverExtOneReducedProjection :
    letI := reducedScalars φ Q
    Through.HomCoker U.syz U.cover.i →ₗ[R] D := by
  letI := reducedScalars φ Q
  let E : Stable R U.syz ≃ₗ[R] Through.HomCoker U.syz U.cover.i :=
    nativeIWCoverExtOneSyzygyEquiv U
  let q : Stable R U.syz →ₗ[R] D := (nativeIWDualQOverBase U φ Q).toLinearMap
  exact q.comp E.symm.toLinearMap

theorem nativeIWCoverExtOneReducedProjection_mk (a : Module.End R U.syz) :
    letI := reducedScalars φ Q
    (nativeIWCoverExtOneReducedProjection U φ Q).toFun
      ((LinearMap.range (Through.restrict U.syz U.cover.i)).mkQ a) =
      (U.dualQ φ Q).toRingHom.toFun (stableClass a) := by
  letI := reducedScalars φ Q
  let E : Stable R U.syz ≃ₗ[R] Through.HomCoker U.syz U.cover.i :=
    nativeIWCoverExtOneSyzygyEquiv U
  let q : Stable R U.syz →ₗ[R] D := (nativeIWDualQOverBase U φ Q).toLinearMap
  let p : Module.End R U.syz →ₗ[R] Through.HomCoker U.syz U.cover.i :=
    (LinearMap.range (Through.restrict U.syz U.cover.i)).mkQ
  have he : E.toEquiv.toFun (stableClass a) = p a :=
    nativeIWCoverExtOneSyzygyEquiv_mk U a
  have hq : E.toEquiv.symm.toFun (p a) = stableClass a :=
    (congrArg E.toEquiv.symm.toFun he.symm).trans (E.symm_apply_apply (stableClass a))
  change q.toFun (E.toEquiv.symm.toFun (p a)) = _
  exact (congrArg q.toFun hq).trans (nativeIWDualQOverBase_apply U φ Q (stableClass a))

theorem nativeIWCoverExtOneReducedProjection_surjective :
    letI := reducedScalars φ Q
    Function.Surjective (nativeIWCoverExtOneReducedProjection U φ Q).toFun := by
  letI := reducedScalars φ Q
  intro d
  obtain ⟨x, hx⟩ := U.dualQ_onto φ Q d
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨(LinearMap.range (Through.restrict U.syz U.cover.i)).mkQ a,
    (nativeIWCoverExtOneReducedProjection_mk U φ Q a).trans hx⟩

#print axioms nativeIWCoverExtOneReducedProjection_mk
#print axioms nativeIWCoverExtOneReducedProjection_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
