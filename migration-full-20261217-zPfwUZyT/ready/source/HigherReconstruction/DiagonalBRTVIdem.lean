import HigherReconstruction.DiagonalBRTVNewton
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

namespace Rules
variable (r : Rules A D N) {x : D}

variable {r}

def iterate (a : x ∈ r.z) (s : r.State J x 0) : (n : ℕ) → r.State J x n
  | 0 => s
  | n+1 => (iterate a s n).advance a

theorem adjacent (a : x ∈ r.z) (s : r.State J x 0) (n : ℕ) :
    (iterate a s (n+1)).y - (iterate a s n).y ∈ filtration J N n := by
  rw [iterate,State.advance,add_sub_cancel_left]
  exact map (r.α _) (iterate a s n).order

/-- The correction converges as a homotopy, not just as an endomorphism.
This gives a strict idempotent in the original class even without any
topological assertion about the boundary image. -/
theorem lift [IsAdicComplete J N] [IsHausdorff J D]
    (a : x ∈ r.z) (h : N) (e : err x = r.δ h) (small : err x ∈ filtration J D 1) :
    ∃ y : N, let q := x + r.δ y; q ∈ r.z ∧ q*q = q := by
  let s : r.State J x 0 := ⟨0,h,by rw [map_zero,add_zero,e],all J h,e ▸ small⟩
  obtain ⟨y,hy⟩ := convergence (J:=J) (fun n => (iterate a s n).y) (adjacent a s)
  refine ⟨y,r.z.add_mem a (r.dz _),sub_eq_zero.mp ?_⟩
  apply IsHausdorff.haus' (I:=J)
  intro n
  rw [SModEq.sub_mem,sub_zero]
  have g : err (x+r.δ (iterate a s n).y) ∈ filtration J D n := by
    rw [(iterate a s n).error]
    exact map r.δ (iterate a s n).order
  apply congruent _ g
  rw [add_sub_add_left_eq_sub,← map_sub]
  exact map r.δ (hy n)

#print axioms adjacent
#print axioms lift
end Rules
end HigherReconstruction.PointRecovery.Newton
end
