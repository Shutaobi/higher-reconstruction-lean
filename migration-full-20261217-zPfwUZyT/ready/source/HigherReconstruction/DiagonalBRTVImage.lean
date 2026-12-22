import HigherReconstruction.DiagonalBRTVBasis
import HigherReconstruction.DiagonalBRTVGauge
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

namespace Coordinates
variable (C : Coordinates x)

def part (n : ℤ) := DiagonalWeights.vectors (Pi.basisFun S C.idx) C.w n

theorem part_iff (n : ℤ) (v : C.idx → S) : v ∈ C.part n ↔ ∀ i, Mono (n+C.w i) (v i) := by
  change (∀ i, Mono (n+C.w i) ((Pi.basisFun S C.idx).repr v i)) ↔ _
  simp only [Pi.basisFun_repr]

def restrict : Module.End S (C.idx → S) := C.take.comp (U.obj.D.comp C.join)

variable (hx : x ∈ cycles U)

include hx in
theorem commute_join (v : C.idx → S) : C.join (C.restrict v) = U.obj.D (C.join v) := by
  change C.join (C.take (U.obj.D (C.join v))) = _
  rw [C.projector,← cycle_commutes hx,C.fix_join]

include hx in
theorem commute_take (v : U.space) : C.restrict (C.take v) = C.take (U.obj.D v) := by
  change C.take (U.obj.D (C.join (C.take v))) = _
  rw [C.projector,cycle_commutes hx,C.fix_take]

/-- The restricted differential squares to p on this finite
homogeneous frame. In particular the image remains a genuine probe. -/
def image (hx : x ∈ cycles U) : Probe (R k I) p where
  space := C.idx → S
  obj :=
    { part := C.part
      D := C.restrict
      homogeneous := by
        intro n v hv
        exact (C.part_iff (n+1) _).mpr (C.take_deg (n+1) _
          (U.obj.homogeneous n _ (C.join_deg n _ ((C.part_iff n v).mp hv))))
      square := by
        intro v
        change C.take (U.obj.D (C.join (C.restrict v))) = _
        rw [C.commute_join hx,U.obj.square,map_smul,C.back] }
  frame :=
    { idx := C.idx
      b := Pi.basisFun S C.idx
      w := C.w
      grade := fun _ => rfl }

#print axioms commute_join
#print axioms commute_take
#print axioms image
end Coordinates

end HigherReconstruction.PointRecovery.Projector
end
