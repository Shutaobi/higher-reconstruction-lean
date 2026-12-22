import HROriginalKMPushoutQuotientKernel

/-! The same pushout kernel formula at the abstract categorical
boundary. Each concrete large ring is instantiated only afterwards. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPushoutQuotientKernel
universe u

theorem pushoutSurjectiveOld_kernel_hom {R A B Q : CommRingCat.{u}}
    {f : R ⟶ A} {s : R ⟶ B} {a : A ⟶ Q} {b : B ⟶ Q}
    (P : IsPushout f s a b) (hf : Function.Surjective f.hom) :
    RingHom.ker b.hom = (RingHom.ker f.hom).map s.hom := by
  have h : IsPushout (CommRingCat.ofHom f.hom) (CommRingCat.ofHom s.hom)
      (CommRingCat.ofHom a.hom) (CommRingCat.ofHom b.hom) := P
  exact pushoutSurjectiveOld_kernel h hf

#print axioms pushoutSurjectiveOld_kernel_hom
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPushoutQuotientKernel
