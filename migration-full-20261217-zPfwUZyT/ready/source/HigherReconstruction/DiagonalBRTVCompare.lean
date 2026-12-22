import HigherReconstruction.DiagonalBRTVFromTest
import HigherReconstruction.DiagonalBRTVPost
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

namespace Slice
variable {A : Type v} [CommRing A] {p : Periodic A} (φ : k →+* A)
    {U V X Y Z T : Probe A p}
open ConeTransport

namespace FromTest
variable {φ}
variable (c : (factors p φ).dg.Test X V Z)

abbrev standard : (factors p φ).dg.Test X V (ext c).join :=
  (Regrade.up X).standard φ (ext c)

theorem factor (T : Probe A p) (n : ℤ) (x : (mappingCone (Table.post T c.f)).X n) :
    (c.check T).app n x =
      ((Table.post T (cycle c)).comp ((standard c).check T)).app n x := by
  apply Subtype.ext
  apply LinearMap.ext
  intro t
  change (leg c).val (x.1.val t) + (h c).val (x.2.val t) =
    (arrow c).val ((show Ar T (ext c).join n from
      (((Regrade.up X).standard φ (ext c)).check T).app n (x.1,x.2)).val t)
  rw [Regrade.evaluate]
  exact add_comm _ _

theorem comparison_match (hc : c.represents) :
    Nonempty ((factors p φ).dg.Match (ext c).join Z) := by
  apply Table.post_match (cycle c)
  intro T
  exact cancel_pre (strictIso _ ((Regrade.up X).bijective φ (ext c) T))
    ((hc T).congr (factor c T))

#print axioms factor
#print axioms comparison_match
end FromTest

end Slice
end HigherReconstruction.PointRecovery.Morita
end
