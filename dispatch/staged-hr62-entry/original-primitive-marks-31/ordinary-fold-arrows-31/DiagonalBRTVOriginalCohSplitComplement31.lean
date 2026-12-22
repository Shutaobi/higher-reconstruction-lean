import HigherReconstruction.DiagonalBRTVOriginalProjectionCategory31

/-! The genuine ordinary complement of a given coherent split
inclusion: the kernel of its actual retraction, with its actual split
surjection. No noetherian hypothesis or choice of another cokernel is
needed to prove finiteness. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u
variable {R : Type u} [CommRing R] {A B : Coh R}
variable (i : A.M →ₗ[R] B.M) (p : B.M →ₗ[R] A.M) (hi : p.comp i = LinearMap.id)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

def originalCohSplitComplementProj31 : B.M →ₗ[R] LinearMap.ker p :=
  (LinearMap.id-i.comp p).codRestrict _ (by
    intro x
    apply LinearMap.mem_ker.mpr
    have hx := LinearMap.congr_fun hi (p x)
    change p (i (p x)) = p x at hx
    change p (x-i (p x)) = 0
    rw [map_sub,hx,sub_self])

theorem originalCohSplitComplement_retract31 :
    (originalCohSplitComplementProj31 i p hi).comp (LinearMap.ker p).subtype = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change x.val-i (p x.val) = x.val
  rw [LinearMap.mem_ker.mp x.property,map_zero,sub_zero]

theorem originalCohSplitComplement_onto31 :
    Function.Surjective (originalCohSplitComplementProj31 i p hi) := by
  intro x
  exact ⟨x.val,LinearMap.congr_fun (originalCohSplitComplement_retract31 i p hi) x⟩

def originalCohSplitComplement31 : Coh R where
  M := LinearMap.ker p
  finite := Module.Finite.of_surjective (originalCohSplitComplementProj31 i p hi)
    (originalCohSplitComplement_onto31 i p hi)

theorem originalCohSplitComplement_proj_inc_zero31 :
    (originalCohSplitComplementProj31 i p hi).comp i = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change i x-i (p (i x)) = 0
  have hx := LinearMap.congr_fun hi x
  change p (i x) = x at hx
  rw [hx,sub_self]

theorem originalCohSplitComplement_ret_inc_zero31 :
    p.comp (LinearMap.ker p).subtype = 0 := by
  apply LinearMap.ext
  intro x
  exact LinearMap.mem_ker.mp x.property

theorem originalCohSplitComplement_sum31 :
    i.comp p + (LinearMap.ker p).subtype.comp (originalCohSplitComplementProj31 i p hi) =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  change i (p x) + (x-i (p x)) = x
  rw [add_sub_cancel_comm]

#print axioms originalCohSplitComplement31
#print axioms originalCohSplitComplement_retract31
#print axioms originalCohSplitComplement_proj_inc_zero31
#print axioms originalCohSplitComplement_ret_inc_zero31
#print axioms originalCohSplitComplement_sum31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
