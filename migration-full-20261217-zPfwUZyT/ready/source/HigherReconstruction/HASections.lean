import HigherReconstruction.HAExact

/-!
# All positive Čech cohomology vanishes after cutting, H⁰ specializes exactly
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



variable {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
    {i : A →ₗ[R] P} {d₀ : P →ₗ[R] N 0} {d : ∀ n, N n →ₗ[R] N (n+1)} {t : R}

theorem augmented (h : Augmented i d₀ d) (r : ∀ n, Regular t (N n)) :
    Augmented (M:=fun n => Mod t (N n)) (cut t i) (cut t d₀)
      (fun n => cut t (d n)) :=
  ⟨inject_cut h.inject h.zero (r 0),
   exact_cut h.zero h.one (r 1),
   exact_cut h.one (h.higher 0) (r 2),
   fun n => exact_cut (h.higher n) (h.higher (n+1)) (r (n+3))⟩

def toCycles (t : R) (i : A →ₗ[R] P) (d₀ : P →ₗ[R] Q) (z : Function.Exact i d₀) : A →ₗ[R] LinearMap.ker (cut t d₀) :=
  ((reduce t P).comp i).codRestrict _ (fun x => by
    rw [LinearMap.mem_ker,LinearMap.comp_apply,cut_apply,z.apply_apply_eq_zero,map_zero])

theorem in_chart (z : Function.Exact i d₀) (x : A) :
    (toCycles t i d₀ z x).val = reduce t P (i x) := rfl


theorem cycle_onto (h : Augmented i d₀ d) (r : Regular t (N 1)) :
    Function.Surjective (toCycles t i d₀ h.zero) := by
  intro x
  obtain ⟨a,ha⟩ := (exact_cut h.zero h.one r x.val).mp x.property
  obtain ⟨b,rfl⟩ := onto t A a
  exact ⟨b,Subtype.ext ha⟩

theorem cycle_zero (h : Augmented i d₀ d) (r : Regular t (N 0)) (x : A) :
    toCycles t i d₀ h.zero x = 0 ↔ ∃ y, t • y = x := by
  rw [←zero t]
  constructor
  · intro e
    apply inject_cut h.inject h.zero r
    rw [map_zero]
    exact congrArg Subtype.val e
  · intro e
    apply Subtype.ext
    change cut t i (reduce t A x) = 0
    rw [e,map_zero]

#print axioms augmented
#print axioms cycle_onto
#print axioms cycle_zero

end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

