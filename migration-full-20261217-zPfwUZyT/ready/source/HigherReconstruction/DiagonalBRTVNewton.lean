import HigherReconstruction.DiagonalBRTVFormula
noncomputable section
namespace HigherReconstruction.PointRecovery.Newton
universe u v w z
variable {A : Type u} [CommRing A] {J : Ideal A}
    {E : Type v} [AddCommGroup E] [Module A E]
    {N : Type w} [AddCommGroup N] [Module A N]
    {T : Type z} [AddCommGroup T] [Module A T]
    {i j : ℕ}
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 3500


variable {D : Type v} [Ring D] [Algebra A D]

/-- δ is the boundary into degree zero, z the degree-zero cycles, α
the left action on maps of degree −1. No completeness of the module
of boundaries or continuity of a choice of representatives is used. -/
structure Rules (A : Type u) [CommRing A] (D : Type v) [Ring D] [Algebra A D]
    (N : Type w) [AddCommGroup N] [Module A N] where
  δ : N →ₗ[A] D
  α : D →ₗ[A] N →ₗ[A] N
  z : Subring D
  dz : ∀ h, δ h ∈ z
  act : ∀ {x}, x ∈ z → ∀ h, δ (α x h) = x * δ h

namespace Rules
variable (r : Rules A D N) {x : D}

/-- At every step keep a homotopy from the fixed cycle x and a
second homotopy of increasing adic order witnessing the defect. -/
structure State (J : Ideal A) (x : D) (n : ℕ) where
  y : N
  h : N
  error : err (x + r.δ y) = r.δ h
  order : h ∈ filtration J N n
  small : r.δ h ∈ filtration J D 1

variable {r}

theorem sign_mem (a : x ∈ r.z) : sign x ∈ r.z :=
  r.z.sub_mem (r.z.sub_mem r.z.one_mem a) a

theorem cubic_mem (a : x ∈ r.z) : cubic x ∈ r.z := by
  have b := r.z.add_mem (r.z.add_mem (r.z.add_mem a a) a) a
  exact r.z.sub_mem (r.z.sub_mem (r.z.sub_mem b r.z.one_mem) r.z.one_mem) r.z.one_mem

def State.advance (a : x ∈ r.z) (s : r.State J x i) : r.State J x (i+1) where
  y := s.y + r.α (sign (x + r.δ s.y)) s.h
  h := r.α (cubic (r.δ s.h) * (r.δ s.h)) s.h
  error := by
    rw [map_add,r.act (sign_mem (r.z.add_mem a (r.dz _))),← add_assoc,
      r.act (r.z.mul_mem (cubic_mem (r.dz _)) (r.dz _)),← s.error,improve]
  order := by
    rw [add_comm i]
    exact bilinear r.α (left s.small _) s.order
  small := by
    rw [r.act (r.z.mul_mem (cubic_mem (r.dz _)) (r.dz _))]
    exact left s.small _

#print axioms State.advance
end Rules
end HigherReconstruction.PointRecovery.Newton
end
