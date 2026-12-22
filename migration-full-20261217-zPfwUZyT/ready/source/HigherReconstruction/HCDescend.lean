import HigherReconstruction.HCScalars

/-!
# A canonical comparison from two surjections with exactly the same kernel
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R S X Y : Type u} [CommRing R] [CommRing S]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
set_option maxHeartbeats 1300000



namespace FibreMap
variable {T : Type u} [AddCommGroup T] [Module S T]
    (f : FibreMap R S) (u : X →ₛₗ[f.q] T) (v : X →ₗ[R] Y)
    (su : Function.Surjective u) (sv : Function.Surjective v)
    (same : ∀ x, u x=0 ↔ v x=0)

include same in
theorem equal (x y : X) : u x = u y ↔ v x = v y := by
  rw [←sub_eq_zero,←map_sub,same,map_sub,sub_eq_zero]

variable [Module S Y] (compat : ∀ r (y : Y), f.q r • y = r • y)

include su sv same compat in
theorem compare :
    ∃ w : T ≃ₗ[S] Y, ∀ x : X, w (u x) = v x := by
  let p (z : T) := v (su z).choose
  have hp (x : X) : p (u x) = v x := (f.equal u v same _ _).mp (su _).choose_spec
  let g : T →ₗ[S] Y := {
    toFun := p
    map_add' := by
      intro x y
      obtain ⟨a,rfl⟩ := su x
      obtain ⟨b,rfl⟩ := su y
      rw [←map_add,hp,hp,hp,map_add]
    map_smul' := by
      intro r x
      obtain ⟨b,rfl⟩ := su x
      obtain ⟨a,rfl⟩ := f.onto r
      change p (f.q a • u b) = f.q a • p (u b)
      rw [←map_smulₛₗ,hp,hp,map_smul,compat] }
  have h : Function.Bijective g := by
    constructor
    · intro x y
      obtain ⟨a,rfl⟩ := su x
      obtain ⟨b,rfl⟩ := su y
      change p (u a) = p (u b) → _
      rw [hp,hp]
      exact (f.equal u v same a b).mpr
    · intro x
      obtain ⟨a,rfl⟩ := sv x
      exact ⟨u a,hp a⟩
  exact ⟨LinearEquiv.ofBijective g h,hp⟩

#print axioms compare
end FibreMap

end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

