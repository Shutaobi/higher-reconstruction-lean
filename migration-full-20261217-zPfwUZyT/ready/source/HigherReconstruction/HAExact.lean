import HigherReconstruction.HAMod

/-!
# Cocycle lifting modulo t uses only regularity one step further
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open scoped TensorProduct
universe u
variable {R A P Q L W : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q] [AddCommGroup L] [Module R L]
  [AddCommGroup W] [Module R W]
set_option maxHeartbeats 1200000



variable {i : A →ₗ[R] P} {d : P →ₗ[R] Q} {g : Q →ₗ[R] L} {t : R}

theorem lift_cycle (z : Function.Exact i d) (h : Function.Exact d g)
    (r : Regular t L) (x : P) (hx : reduce t Q (d x) = 0) :
    ∃ y, reduce t P (i y) = reduce t P x := by
  obtain ⟨a,ha⟩ := (zero t _).mp hx
  have h' : g a = 0 := kills_zero t r _ (by
    rw [←map_smul,ha,h.apply_apply_eq_zero])
  obtain ⟨b,rfl⟩ := (h a).mp h'
  obtain ⟨y,hy⟩ := (z (x - t • b)).mp (by rw [map_sub,map_smul,ha,sub_self])
  exact ⟨y,by rw [hy,map_sub,kill,sub_zero]⟩

theorem exact_cut (z : Function.Exact i d) (h : Function.Exact d g)
    (r : Regular t L) : Function.Exact (cut t i) (cut t d) := by
  intro x
  obtain ⟨v,rfl⟩ := onto t P x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := lift_cycle z h r v hx
    exact ⟨reduce t A y,hy⟩
  · rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := onto t A y
    rw [←hy,cut_apply,cut_apply,z.apply_apply_eq_zero,map_zero]

theorem inject_cut (hi : Function.Injective i) (z : Function.Exact i d)
    (r : Regular t Q) : Function.Injective (cut t i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨v,rfl⟩ := onto t A x
  rw [cut_apply,zero] at hx
  obtain ⟨a,ha⟩ := hx
  have e : d a = 0 := kills_zero t r _ (by
    rw [←map_smul,ha,z.apply_apply_eq_zero])
  obtain ⟨b,rfl⟩ := (z a).mp e
  exact (zero t _).mpr ⟨b,hi (by rw [map_smul,ha])⟩

#print axioms exact_cut
#print axioms inject_cut

end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

