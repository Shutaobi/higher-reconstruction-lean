import HigherReconstruction.PeifferPureCFExtract
import HigherReconstruction.HHAngularGraphGrid
import HigherReconstruction.OddRoofDiagram

/-! # One actual graph family's pure A4 follows from its mixed system

No second Cattaneo–Felder graph table is chosen. The only formality
premise is the same Program's actual mixed DG identities; the named
curvature transport constructs MC at each completed pure vertex.
-/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Program
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
open PolyComparison.Flow
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K] [Field k] [CharZero k]
  [Fintype I] [DecidableEq I]
  {P : Palette k I} (A : Program K P) (o : Weight.Labels I) {W : ℕ} (hw : 1 < W)
set_option maxHeartbeats 3800000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 240000

/-- Accept the MC vertex proof directly. In particular, the actual
symmetrized mixed graph program may supply it; no DG assertion is
made about an unsymmetrized table. -/
theorem pure_a4_of_mc
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (mc : ∀ f : MvPowerSeries I k, f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3 →
      MC P .even (W:ℤ) (evenPoint P ((A.geometry.family P).actual f))) :
    (A.geometry.family P).A4 := by
  apply Graph.Angular.Family.polarized_of_cubic_squares
  intro f hf
  let N := (A.geometry.family P).actual f
  exact N.grade.square_even_reflect ((even_MC_iff P N large).mp (mc f hf))

/-- The exact family and palette that occur at this Program's vertex.
This proves no DG identities for a different palette's mixed schedule. -/
theorem pure_a4 (e : DR214 P o W) (d : (A.series o hw).DG o)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ)) :
    (A.geometry.family P).A4 := by
  have w3 : 3 < W := by omega
  apply A.pure_a4_of_mc large
  intro f hf
  have mc := (A.series o hw).takes e d (Weight.source_point o w3 hf)
  rw [A.star o hw w3 hf] at mc
  exact mc

#print axioms pure_a4
#print axioms pure_a4_of_mc
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Program

