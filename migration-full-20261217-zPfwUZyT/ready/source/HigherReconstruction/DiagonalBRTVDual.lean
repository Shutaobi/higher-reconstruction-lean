import HigherReconstruction.DiagonalBRTVColumn
noncomputable section
namespace HigherReconstruction.PointRecovery.Projector
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000


universe w
variable {M : Type w} [AddCommGroup M] [Module (R k I) M]

variable {x : zeroEnd U}
local notation "S" => Periodic (R k I)

/-- Finite homogeneous coordinates on a summand. There is no grading
condition on an arbitrary Laurent sum; both maps preserve all actual
homogeneous pieces separately. -/
structure Coordinates (x : zeroEnd U) where
  idx : Type
  [fin : Fintype idx]
  w : idx → ℤ
  join : (idx → S) →ₗ[S] U.space
  take : U.space →ₗ[S] (idx → S)
  join_deg : ∀ n v, (∀ i, Mono (n + w i) (v i)) → join v ∈ U.obj.part n
  take_deg : ∀ n v, v ∈ U.obj.part n → ∀ i, Mono (n + w i) (take v i)
  back : ∀ v, take (join v) = v
  projector : ∀ v, join (take v) = x.val v

attribute [instance] Coordinates.fin

namespace Coordinates
variable (C : Coordinates x)

def empty (U : Probe (R k I) p) : Coordinates (0 : zeroEnd U) where
  idx := Empty
  w := Empty.elim
  join := 0
  take := 0
  join_deg _ _ _ := Submodule.zero_mem _
  take_deg _ _ _ i := Empty.elim i
  back _ := Subsingleton.elim _ _
  projector _ := rfl

theorem fix_join (v : C.idx → S) : x.val (C.join v) = C.join v := by
  rw [← C.projector,C.back]

theorem fix_take (v : U.space) : C.take (x.val v) = C.take v := by
  rw [← C.projector,C.back]

#print axioms fix_join
#print axioms fix_take
end Coordinates
end HigherReconstruction.PointRecovery.Projector
end
