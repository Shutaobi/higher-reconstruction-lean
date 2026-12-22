import HigherReconstruction.ILFrame
import HigherReconstruction.IKCompare
import HigherReconstruction.D5GeoKernelDuality
import HigherReconstruction.D5GeoSuperMark
import HigherReconstruction.D5GeoPointPeriod
import HigherReconstruction.D5GeoDGPath

/-!
# The two actual signed periods and H⁰ mark from the unrolling of the chosen presentation
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)


open ResidueDual ResidueDual.Series Fibre Fibre.Frame Odd
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

namespace Order
variable (A : Order k R M) [Module k M] [IsScalarTower k R M]
  [Algebra k A.S] [Module A.S M]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M]
  (G : A.Model)

local notation "φ₀" => (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M)
local notation "Q₀" => A.pack.chart
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 160000

open HHBarMap HHBarMap.DGSide PeriodFold MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
variable {L : AlgebraDG k} (z : COS.Zigzag (Roll.L k G.F) L)

def orbit : Period L := (Graded.path z).period (Roll.period k G.F)
def point : Mark L (Stable R M) :=
  (Graded.path z).mark (Roll.mark ((G.U.even k).transport φ₀))

omit [Module k M] [IsScalarTower k R M] [IsScalarTower A.S R M] [IsScalarTower k A.S M] in
theorem positive :
    cls L 2 (A.orbit G z).x =
      z.equiv 2 ((Roll.classesE k G.F (i:=2) rfl).q (G.F.unity k)) :=
  (Graded.path z).period_x (Roll.period k G.F)

omit [Module k M] [IsScalarTower k R M] [IsScalarTower A.S R M] [IsScalarTower k A.S M] in
theorem negative :
    cls L (-2) (A.orbit G z).y =
      z.equiv (-2) ((Roll.classesE k G.F (i:=-2) rfl).q (G.F.unity k)) :=
  (Graded.path z).period_y (Roll.period k G.F)

theorem point_eq (x : G.F.ZE k) :
    (A.point G z).label (z.equiv 0 ((Roll.classesE k G.F (i:=0) rfl).q x)) =
      (G.U.even k).classes.q x := by
  exact Roll.marked ((G.U.even k).transport φ₀) (Graded.path z) x

#print axioms orbit
#print axioms point
#print axioms positive
#print axioms negative
#print axioms point_eq
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

