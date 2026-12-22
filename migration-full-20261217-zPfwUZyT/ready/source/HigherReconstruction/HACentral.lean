import HigherReconstruction.HASections

/-!
# Full central-fibre comparison for the augmented cochains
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

structure Central (t : R) (i : A →ₗ[R] P) (d₀ : P →ₗ[R] N 0)
    (d : ∀ n, N n →ₗ[R] N (n+1)) : Prop where
  original : Augmented i d₀ d
  regular : ∀ n, Regular t (N n)
  reduced : Augmented (M:=fun n => Mod t (N n)) (cut t i) (cut t d₀)
      (fun n => cut t (d n))
  onto : Function.Surjective (toCycles t i d₀ original.zero)
  kernel : ∀ x, toCycles t i d₀ original.zero x = 0 ↔ ∃ y, t • y = x

theorem central (h : Augmented i d₀ d) (r : ∀ n, Regular t (N n)) :
    Central t i d₀ d := ⟨h,r,augmented h r,cycle_onto h (r 1),cycle_zero h (r 0)⟩

namespace Central

variable (s : Central t i d₀ d)

/-- The actual H⁰ is the kernel in degree zero. -/
def identify : Mod t A ≃ₗ[R] LinearMap.ker (cut t d₀) := by
  let u := toCycles t i d₀ s.original.zero
  have hk : multiples t A = LinearMap.ker u := Submodule.ext fun x => (s.kernel x).symm
  exact (Submodule.quotEquivOfEq _ _ hk).trans (u.quotKerEquivOfSurjective s.onto)

theorem identify_at (x : A) : (s.identify (reduce t A x)).val = reduce t P (i x) := rfl

#print axioms identify
#print axioms identify_at
end Central

end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

