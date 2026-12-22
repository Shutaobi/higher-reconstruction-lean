import HigherReconstruction.PeifferOrdinaryExt
import HigherReconstruction.Spine

/-! # Right simple modules under restriction by a quotient

The split and off-diagonal fields needed in Spine.CYPair are proved
for actual intertwiner spaces by Schur's lemma and the given field
root condition. No multiplicities are supplied.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open HHPrimitive COS HHBarMap
universe u

variable {k R A : Type u} [Field k] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]

section Schur
variable [Module R X] [Module R Y] [IsSimpleModule R X] [IsSimpleModule R Y]

omit [Algebra k R] in
theorem off (ne : ¬Nonempty (X ≃ₗ[R] Y)) : Subsingleton (Y →ₗ[R] X) := by
  have h (f : Y →ₗ[R] X) : f = 0 := f.bijective_or_eq_zero.resolve_left
    (fun a => ne ⟨(LinearEquiv.ofBijective f a).symm⟩)
  exact ⟨fun f g => (h f).trans (h g).symm⟩

omit [IsSimpleModule R Y] in
theorem diagonal [Module k X] [IsScalarTower k R X] [FiniteDimensional k X]
    (roots : Block.RootCondition k) (same : Nonempty (X ≃ₗ[R] Y)) :
    Nonempty ((Y →ₗ[R] X) ≃ₗ[k] k) := by
  letI := IsSimpleModule.nontrivial R X
  obtain ⟨e⟩ := same
  let m : k →ₗ[k] (Y →ₗ[R] X) := LinearMap.id.smulRight e.symm.toLinearMap
  have bij : Function.Bijective m := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro c h
      obtain ⟨x,n⟩ := exists_ne (0:X)
      have eq : c • (e.symm (e x)) = 0 := LinearMap.congr_fun h (e x)
      rw [e.symm_apply_apply] at eq
      exact (smul_eq_zero.mp eq).resolve_right n
    · intro f
      obtain ⟨c,h⟩ := schur (Block.eigen roots) (f.comp e.toLinearMap)
      refine ⟨c,LinearMap.ext fun y => ?_⟩
      have he : f (e (e.symm y)) = c • e.symm y := h _
      rw [e.apply_symm_apply] at he
      exact he.symm
  exact ⟨(LinearEquiv.ofBijective m bij).symm⟩
end Schur

variable (q : R →ₐ[k] A)
  (X Y : Type u) [AddCommGroup X] [AddCommGroup Y]
  [Module Aᵐᵒᵖ X] [Module Aᵐᵒᵖ Y]

def res : Module Rᵐᵒᵖ X := Module.compHom X (AlgHom.op q).toRingHom

theorem tower [Module k X] [IsScalarTower k Aᵐᵒᵖ X] :
    letI := res q X
    IsScalarTower k Rᵐᵒᵖ X := by
  letI := res q X
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  change (AlgHom.op q) (algebraMap k Rᵐᵒᵖ c) • x = c • x
  rw [AlgHom.commutes, IsScalarTower.algebraMap_smul]

theorem onto_op (onto : Function.Surjective q) : Function.Surjective (AlgHom.op q) := by
  intro y
  obtain ⟨x,e⟩ := onto (MulOpposite.unop y)
  exact ⟨MulOpposite.op x,congrArg MulOpposite.op e⟩

theorem simple (onto : Function.Surjective q) [IsSimpleModule Aᵐᵒᵖ X] :
    letI := res q X
    IsSimpleModule Rᵐᵒᵖ X := by
  letI := res q X
  letI : RingHomSurjective (AlgHom.op q).toRingHom := ⟨onto_op q onto⟩
  let f : X →ₛₗ[(AlgHom.op q).toRingHom] X :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (f.isSimpleModule_iff_of_bijective Function.bijective_id).mpr inferInstance

theorem same (onto : Function.Surjective q) :
    letI := res q X
    letI := res q Y
    Nonempty (X ≃ₗ[Rᵐᵒᵖ] Y) ↔ Nonempty (X ≃ₗ[Aᵐᵒᵖ] Y) := by
  letI := res q X
  letI := res q Y
  constructor
  · rintro ⟨e⟩
    let g : X →ₗ[Aᵐᵒᵖ] Y :=
      { toFun := e
        map_add' := e.map_add
        map_smul' := by
          intro r x
          obtain ⟨a,rfl⟩ := onto_op q onto r
          exact e.map_smul a x }
    exact ⟨LinearEquiv.ofBijective g e.bijective⟩
  · rintro ⟨e⟩
    let g : X →ₗ[Rᵐᵒᵖ] Y :=
      { toFun := e
        map_add' := e.map_add
        map_smul' := fun r x => e.map_smul (AlgHom.op q r) x }
    exact ⟨LinearEquiv.ofBijective g e.bijective⟩

#print axioms diagonal
#print axioms simple
#print axioms same
end HigherReconstruction.PeifferBar.NCCR

