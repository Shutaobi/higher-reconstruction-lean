import HigherReconstruction.PaperJoins.Sec051OriginalJacPowerTorsionAndActualInjectiveLifts

/- Lift the actual prescribed semilinear numerator map across two different
injective resolutions, using a ring isomorphism of coefficient centres.
The target E', F' are both injective. No comparison of choices of
geometric duality normalization is required or assumed. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
universe u
variable {Z W : Type u} [CommRing Z] [CommRing W] (α : Z ≃+* W)

section Extend
variable {X Y V : Type u} [AddCommGroup X] [Module Z X]
    [AddCommGroup Y] [Module Z Y] [AddCommGroup V] [Module W V]
    [inj : Module.Injective W V]

/- Pull back the two source modules along α⁻¹; now use the real injectivity
of the target over W and turn the extension back into a semilinear map. -/
include inj in
theorem semilinearExtendAlongMono51 (f : X →ₗ[Z] Y) (hf : Function.Injective f)
    (g : X →ₛₗ[α.toRingHom] V) :
    ∃ h : Y →ₛₗ[α.toRingHom] V, ∀ x, h (f x) = g x := by
  letI : Module W X := Module.compHom X α.symm.toRingHom
  letI : Module W Y := Module.compHom Y α.symm.toRingHom
  let fi : X →ₗ[W] Y := {
    toFun := f, map_add' := f.map_add,
    map_smul' := fun w x => f.map_smul (α.symm w) x }
  let gi : X →ₗ[W] V := {
    toFun := g, map_add' := g.map_add,
    map_smul' := fun w x => by
      change g (α.symm w • x) = w • g x
      rw [g.map_smulₛₗ]
      exact congrArg (fun d : W => d • g x) (α.apply_symm_apply w) }
  obtain ⟨hi,hih⟩ := inj.out fi hf gi
  let h : Y →ₛₗ[α.toRingHom] V := {
    toFun := hi, map_add' := hi.map_add,
    map_smul' := fun a y => by
      have eq := hi.map_smul (α a) y
      change hi (α.symm (α a) • y) = α a • hi y at eq
      rw [α.symm_apply_apply] at eq
      exact eq }
  exact ⟨h,hih⟩
end Extend

section Cross
variable {B E F B' E' F' : Type u}
    [AddCommGroup B] [Module Z B] [AddCommGroup E] [Module Z E] [AddCommGroup F] [Module Z F]
    [AddCommGroup B'] [Module W B'] [AddCommGroup E'] [Module W E'] [AddCommGroup F'] [Module W F']
    (j : B →ₗ[Z] E) (f : E →ₗ[Z] F) (hj : Function.Injective j)
    (h0 : LinearMap.ker f = LinearMap.range j)
    (j' : B' →ₗ[W] E') (f' : E' →ₗ[W] F')
    (h0' : LinearMap.ker f' = LinearMap.range j')
    [injE' : Module.Injective W E'] [injF' : Module.Injective W F']

include hj h0 h0' injE' injF' in
theorem actualFirstTwoSemilinearInjectiveLifts51 (v : B →ₛₗ[α.toRingHom] B') :
    ∃ (u0 : E →ₛₗ[α.toRingHom] E') (u1 : F →ₛₗ[α.toRingHom] F'),
      (∀ b, u0 (j b) = j' (v b)) ∧ (∀ e, u1 (f e) = f' (u0 e)) := by
  obtain ⟨u0,hu0⟩ := semilinearExtendAlongMono51 α j hj (j'.comp v)
  have huj (b : B) : u0 (j b) = j' (v b) := hu0 b
  have kills : LinearMap.ker f ≤ LinearMap.ker (f'.comp u0) := by
    intro e he
    have h : e ∈ LinearMap.range j := by rw [←h0]; exact he
    obtain ⟨b,rfl⟩ := h
    change f' (u0 (j b)) = 0
    rw [huj]
    have h : j' (v b) ∈ LinearMap.ker f' := by rw [h0']; exact ⟨v b,rfl⟩
    exact h
  let q : LinearMap.range f →ₛₗ[α.toRingHom] F' :=
    ((LinearMap.ker f).liftQ (f'.comp u0) kills).comp
      (LinearMap.quotKerEquivRange f).symm.toLinearMap
  have hq (e : E) : q (LinearMap.rangeRestrict f e) = f' (u0 e) := by
    change (LinearMap.ker f).liftQ (f'.comp u0) kills
      ((LinearMap.quotKerEquivRange f).symm ⟨f e,⟨e,rfl⟩⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  obtain ⟨u1,hu1⟩ := semilinearExtendAlongMono51 α
    (LinearMap.range f).subtype Subtype.val_injective q
  exact ⟨u0,u1,huj,fun e => (hu1 (LinearMap.rangeRestrict f e)).trans (hq e)⟩
end Cross

#print axioms semilinearExtendAlongMono51
#print axioms actualFirstTwoSemilinearInjectiveLifts51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
end
