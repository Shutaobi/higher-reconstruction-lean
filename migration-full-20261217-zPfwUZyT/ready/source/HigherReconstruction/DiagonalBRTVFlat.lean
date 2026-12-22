import HigherReconstruction.DiagonalBRTVPlane
import HigherReconstruction.DiagonalBRTVImage
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}



namespace Z2
open DiagonalRect LaurentEvaluateOne
variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} {r m : ℤ}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

namespace Plane
open DiagonalPowerBoxes PointRecovery.Projector
variable {I : Type v} {p' : Periodic (R k I)} {U' : Probe (R k I) p'}
    {q : zeroEnd U'} (C : Coordinates q)
local notation "O" => R k I

def shapeOf : Shape := ⟨C.idx,C.w⟩

abbrev flat := ((shapeOf C).blank O).obj.part 0

def join : flat C →ₗ[O] U'.obj.part 0 :=
  ((C.join.restrictScalars O).domRestrict (flat C)).codRestrict _ (by
    intro x
    exact C.join_deg 0 _ ((C.part_iff 0 _).mp x.property))

def take : U'.obj.part 0 →ₗ[O] flat C :=
  ((C.take.restrictScalars O).domRestrict (U'.obj.part 0)).codRestrict _ (by
    intro x
    exact (C.part_iff 0 _).mpr (C.take_deg 0 _ x.property))

theorem back (x : flat C) : take C (join C x) = x := Subtype.ext (C.back x.val)

theorem projector (x : U'.obj.part 0) : (join C (take C x)).val = q.val x.val :=
  C.projector x.val

theorem free : Module.Free O (flat C) :=
  Module.Free.of_basis (Fold.basis ((shapeOf C).blank O) 0)

#print axioms back
#print axioms projector
#print axioms free
end Plane

end Z2
end HigherReconstruction.PointRecovery.Morita
end
