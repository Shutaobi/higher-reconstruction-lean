import HigherReconstruction.DiagonalBRTVReplete
import HigherReconstruction.DiagonalBRTVTest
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

theorem post_match (a : L.ZMap X Y 0) (h : ∀ t, Quasi (post t a)) :
    Nonempty (L.Match X Y) := by
  obtain ⟨b,hb⟩ := (onH_bij _ (h Y) 0).surjective (L.ident Y)
  rw [postH] at hb
  have f : L.Invertible (degreeZero a) := by
    refine ⟨b,(onH_bij _ (h X) 0).injective ?_,hb⟩
    rw [postH,postH,← Karoubi.assoc,hb,(unitH _).1,(unitH _).2]
  exact f.matching

#print axioms post_match

end Table
end HigherReconstruction.PointRecovery.Morita
end
