import HigherReconstruction.D5GeoCechRebase

/-!
# Positive cohomology as a quotient of actual cycles

The denominator is the preimage of im(f) under ker(g) ↪ Y; for a
complex this is the usual image in the cycle module.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Cech
variable {R X Y Z : Type*} [CommRing R] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module R X] [Module R Y] [Module R Z]

abbrev Coh (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) :=
  LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype

theorem vanishes {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z} (e : Function.Exact f g) :
    Subsingleton (Coh f g) := by
  suffices z : ∀ a : Coh f g, a = 0 from ⟨fun a b => (z a).trans (z b).symm⟩
  intro a
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr ((e x.val).mp x.property)

variable {X' Y' Z' : Type*} [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup Z']
  [Module R X'] [Module R Y'] [Module R Z']

def transport (u : X ≃ₗ[R] X') (v : Y ≃ₗ[R] Y') (f : X →ₗ[R] Y) : X' →ₗ[R] Y' :=
  v.toLinearMap.comp (f.comp u.symm.toLinearMap)

theorem transport_pair (u : X ≃ₗ[R] X') (v : Y ≃ₗ[R] Y') (w : Z ≃ₗ[R] Z')
    {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z} (e : Function.Exact f g) :
    Function.Exact (transport u v f) (transport v w g) := by
  intro y
  change w (g (v.symm y)) = 0 ↔ ∃ x, v (f (u.symm x)) = y
  rw [map_eq_zero_iff w w.injective,e]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨u x,by rw [u.symm_apply_apply,hx,v.apply_symm_apply]⟩
  · rintro ⟨x,hx⟩
    exact ⟨u.symm x,by rw [← hx,v.symm_apply_apply]⟩

universe u v
variable {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
  {N : ℕ → Type v} [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]

def positive (d₀ : Y →ₗ[R] M 0) (d : ∀ n, M n →ₗ[R] M (n+1)) : ℕ → Type u
  | 0 => Coh d₀ (d 0)
  | n+1 => Coh (d n) (d (n+1))

theorem no_positive {i : X →ₗ[R] Y} {d₀ : Y →ₗ[R] M 0} {d : ∀ n, M n →ₗ[R] M (n+1)}
    (h : Augmented i d₀ d) (n : ℕ) : Subsingleton (positive d₀ d n) := by
  cases n with
  | zero => exact vanishes h.one
  | succ n => exact vanishes (h.higher n)

theorem no_positive_after {i : X →ₗ[R] Y} {d₀ : Y →ₗ[R] M 0}
    {d : ∀ n, M n →ₗ[R] M (n+1)}
    (h : Augmented i d₀ d) (u : Y ≃ₗ[R] Y') (v : ∀ n, M n ≃ₗ[R] N n)
    (n : ℕ) : Subsingleton
      (positive (M:=N) (transport u (v 0) d₀) (fun j => transport (v j) (v (j+1)) (d j)) n) := by
  cases n with
  | zero => exact vanishes (transport_pair u (v 0) (v 1) h.one)
  | succ n => exact vanishes (transport_pair (v n) (v (n+1)) (v (n+2)) (h.higher n))

end Cech

end HigherReconstruction.D5Contact.Formal.Geometry
