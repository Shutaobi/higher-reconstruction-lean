import HigherReconstruction.DiagonalKunnethProjection
import HigherReconstruction.DiagonalAcyclic

/-! Acyclic complexes of k-vector spaces admit a k-linear contraction
on their original terms. No finite-dimensional or boundedness premise
is used. This contraction deliberately need not be R-linear. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched

open DiagonalTower (Cochain)
open DiagonalKunneth (liftD d_liftD)
universe u v
variable {k : Type u} [Field k]

def fieldAcyclicContract31 (C : Cochain.{u,v} k) (n : ℤ) :
    C.X (n+1) →ₗ[k] C.X n :=
  (liftD C n).comp (LinearMap.id - (liftD C (n+1)).comp (C.d (n+1)))

theorem fieldAcyclicContract31_app (C : Cochain.{u,v} k) (hC : Acyclic C)
    (n : ℤ) (x : C.X (n+1)) :
    C.d n (fieldAcyclicContract31 C n x) +
      fieldAcyclicContract31 C (n+1) (C.d (n+1) x) = x := by
  let z := x - liftD C (n+1) (C.d (n+1) x)
  have hz : C.d (n+1) z = 0 := by
    change C.d (n+1) (x - liftD C (n+1) (C.d (n+1) x)) = 0
    rw [map_sub,d_liftD,sub_self]
  obtain ⟨y,hy⟩ := hC n z hz
  have hz' : C.d n (liftD C n z) = z := by
    rw [← hy,d_liftD]
  change C.d n (liftD C n z) +
    liftD C (n+1) (C.d (n+1) x - liftD C (n+1+1) (C.d (n+1+1) (C.d (n+1) x))) = x
  rw [hz',C.dd,map_zero,sub_zero]
  exact sub_add_cancel x (liftD C (n+1) (C.d (n+1) x))

#print axioms fieldAcyclicContract31_app
end HigherReconstruction.DiagonalEnriched
end
