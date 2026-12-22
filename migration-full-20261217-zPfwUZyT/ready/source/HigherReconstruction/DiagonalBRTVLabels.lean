import HigherReconstruction.DiagonalBRTVPull
import HigherReconstruction.DiagonalEnhancementRestrict
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Table
variable {L M : Table.{u,v,w} k S} {X Y Z T : S}
open ConeTransport

universe a
variable {J : Type a} (x : J → S) {u v w : J}

/-- Testing on a surjective family of labels loses no modules from
the Yoneda criterion. The family of labels need not be injective. -/
theorem cone_full (onto : Function.Surjective x) :
    (L.full x).IsCone u v w ↔ L.IsCone (x u) (x v) (x w) := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨⟨c.f,c.i,c.h,c.dh⟩,?_⟩
    intro T
    obtain ⟨t,rfl⟩ := onto T
    exact hc t
  · rintro ⟨c,hc⟩
    exact ⟨⟨c.f,c.i,c.h,c.dh⟩,fun t => hc (x t)⟩

#print axioms cone_full

end Table
end HigherReconstruction.PointRecovery.Morita
end
