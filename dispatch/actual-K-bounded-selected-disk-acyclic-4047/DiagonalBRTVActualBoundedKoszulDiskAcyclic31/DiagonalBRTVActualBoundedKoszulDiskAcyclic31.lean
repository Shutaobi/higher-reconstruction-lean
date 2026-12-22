import HigherReconstruction.DiagonalBRTVActualBoundedKoszulDisk31
import HigherReconstruction.DiagonalAcyclic

/-! The same chosen four-slot strict K disk is acyclic as a bounded
ambient cochain. No additional cyclic replacement is chosen. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
open DiagonalTower (Chain Quasi)
open DiagonalEnriched (Acyclic acyclic_iff_cone)
universe u
variable {k I : Type u} [Field k] {F : P k I} (A : KoszulBounded31 F)

theorem actualPlainBoundedDisk_acyclic31 (B : BoundedCoh (P k I)) :
    Acyclic (nativeBoundedDisk31 B).cochain := by
  intro n z hz
  have h₁ : nativeFreeSlotCast31 B (nativeDiskPrevNext31 (n+1)) z.1 = 0 :=
    congrArg Prod.snd hz
  have h₀ : z.1 = 0 :=
    (nativeFreeSlotCast31 B (nativeDiskPrevNext31 (n+1))).injective (h₁.trans (map_zero _).symm)
  refine ⟨((nativeFreeSlotCast31 B (nativeDiskPrevNext31 n)).symm z.2,0),?_⟩
  exact Prod.ext h₀.symm ((nativeFreeSlotCast31 B (nativeDiskPrevNext31 n)).apply_symm_apply z.2)

theorem actualBoundedKoszulDisk_acyclic31 :
    Acyclic (actualBoundedKoszulDisk31 A).base.cochain := by
  let C := nativeBoundedDisk31 A.base
  let f : Chain C.cochain C.cochain :=
    {app := fun n => F • (LinearMap.id : C.cochain.X n →ₗ[P k I] C.cochain.X n)
     comm := by intro n x; change C.cochain.d n (F • x) = F • C.cochain.d n x; exact map_smul _ _ _}
  have ha : Acyclic C.cochain := actualPlainBoundedDisk_acyclic31 A.base
  have hf : Quasi f := by
    constructor
    · intro n x hx
      obtain ⟨z,hz⟩ := ha n x hx
      exact ⟨0,map_zero _,z,by rw [map_zero,zero_add,hz]⟩
    · intro n x hx _
      exact ha n x hx
  change Acyclic (DiagonalTriangle.mappingCone f)
  exact (acyclic_iff_cone f).mpr hf

#print axioms actualPlainBoundedDisk_acyclic31
#print axioms actualBoundedKoszulDisk_acyclic31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
