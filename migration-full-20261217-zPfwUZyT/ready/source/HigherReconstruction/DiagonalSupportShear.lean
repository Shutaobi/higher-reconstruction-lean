import HigherReconstruction.DiagonalSupportPerturb
noncomputable section
namespace HigherReconstruction.PointRecovery
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalRect
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {M N U V : Probe A p}
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
namespace Cones


namespace Perturb
variable (w : Perturb U)
local notation "π₀" => LinearMap.fst (Periodic A) U.space U.space
local notation "π₁" => LinearMap.snd (Periodic A) U.space U.space

theorem lift (n : ℤ) (x : U.space) (hx : x ∈ U.obj.part (n + -1)) : w.a x ∈ U.obj.part n := by
  have e := w.raised _ _ hx
  rwa [show n + -1 + 1 = n by omega] at e

def shear : Ar w.after.cone w.toEven.cone 0 :=
  strict (((π₀) - w.a.comp (π₁)).prod (π₁))
    (fun n _ h => ⟨(U.obj.part n).sub_mem h.1 (w.lift n _ h.2),h.2⟩)

def reverse : Ar w.toEven.cone w.after.cone 0 :=
  strict (((π₀) + w.a.comp (π₁)).prod (π₁))
    (fun n _ h => ⟨(U.obj.part n).add_mem h.1 (w.lift n _ h.2),h.2⟩)

def comparison : Retract w.after.cone w.toEven.cone := by
  apply split w.shear w.reverse
  · rintro ⟨x,y⟩
    apply Prod.ext
    · change U.obj.D ((show U.space from x)-w.a y) =
        U.obj.D x + w.a (w.v x) - w.a (w.v x + -(U.obj.D y + w.a (w.v y)))
      rw [map_sub,map_add,map_neg,map_add,w.square_a,w.anti]
      abel
    · change w.v ((show U.space from x)-w.a y) + -(U.obj.D y) = w.v x + -(U.obj.D y + w.a (w.v y))
      rw [map_sub,w.exchange]
      abel
  · rintro ⟨x,y⟩
    apply Prod.ext
    · change U.obj.D (x+w.a y) + w.a (w.v (x+w.a y)) =
        U.obj.D x + w.a (w.v x + -(U.obj.D y))
      simp only [map_add,w.exchange,w.anti,w.square_a,map_neg]
      abel
    · change w.v (x+w.a y) + -(U.obj.D y + w.a (w.v y)) = w.v x + -(U.obj.D y)
      rw [map_add,w.exchange]
      abel
  · rintro ⟨x,y⟩
    exact Prod.ext (sub_add_cancel x (w.a y)) rfl

theorem step {K : Probe A p} (h : Generated K U) : Generated K w.object :=
  w.after.extract w.square_v (.summand w.comparison (w.toEven.build h))

#print axioms comparison
#print axioms step
end Perturb
end Cones
end HigherReconstruction.PointRecovery
end
