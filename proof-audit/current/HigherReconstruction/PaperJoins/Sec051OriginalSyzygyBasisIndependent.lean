import HigherReconstruction.PaperJoins.Sec051OriginalSyzygyQuotient

noncomputable section
namespace HigherReconstruction.OriginalSyzygyQuotientPC

universe u
variable (R X : Type u) [CommRing R] [AddCommGroup X] [Module R X]
variable {P ι ι' : Type u} [AddCommGroup P] [Module R P] [Fintype ι] [Fintype ι']
variable (B : Module.Basis ι R P) (C : Module.Basis ι' R P)

theorem toTensor_basisIndependent (g : X →ₗ[R] P) :
    toTensor R X B g = toTensor R X C g :=
  (toTensor_E R X C (toTensor R X B g)).symm.trans
    (congrArg (fun f : X →ₗ[R] P => toTensor R X C f) (E_toTensor R X B g))

variable {Y : Type u} [AddCommGroup Y] [Module R Y] (p : P →ₗ[R] Y)

theorem psi_basisIndependent (g : X →ₗ[R] LinearMap.ker p) :
    psi R X B p g = psi R X C p g := by
  apply Subtype.ext
  change (p.rTensor (X →ₗ[R] R)) (toTensor R X B ((LinearMap.ker p).subtype.comp g)) =
    (p.rTensor (X →ₗ[R] R)) (toTensor R X C ((LinearMap.ker p).subtype.comp g))
  exact congrArg (fun z => (p.rTensor (X →ₗ[R] R)) z)
    (toTensor_basisIndependent R X B C ((LinearMap.ker p).subtype.comp g))

variable (hp : Function.Surjective p)

theorem stableEquiv_basisIndependent
    (z : (X →ₗ[R] LinearMap.ker p) ⧸ LinearMap.range (E R X (LinearMap.ker p))) :
    stableEquiv R X B p hp z = stableEquiv R X C p hp z := by
  obtain ⟨g, rfl⟩ := (LinearMap.range (E R X (LinearMap.ker p))).mkQ_surjective z
  exact psi_basisIndependent R X B C p g

theorem stableEquiv_symm_basisIndependent (z : LinearMap.ker (E R X Y)) :
    (stableEquiv R X B p hp).symm z = (stableEquiv R X C p hp).symm z := by
  apply (stableEquiv R X C p hp).injective
  calc
    stableEquiv R X C p hp ((stableEquiv R X B p hp).symm z) =
        stableEquiv R X B p hp ((stableEquiv R X B p hp).symm z) :=
      stableEquiv_basisIndependent R X C B p hp _
    _ = z := (stableEquiv R X B p hp).apply_symm_apply z
    _ = stableEquiv R X C p hp ((stableEquiv R X C p hp).symm z) :=
      ((stableEquiv R X C p hp).apply_symm_apply z).symm

#print axioms toTensor_basisIndependent
#print axioms psi_basisIndependent
#print axioms stableEquiv_basisIndependent
#print axioms stableEquiv_symm_basisIndependent
end HigherReconstruction.OriginalSyzygyQuotientPC
end
