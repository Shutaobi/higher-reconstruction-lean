import HigherReconstruction.DiagonalSection31CFActualOriginalOddStarSamePoint31
import HigherReconstruction.HHAngularCFDictionary
import HigherReconstruction.OddRoofDRSelected

/-! The same original odd scalar vertex is an MC point. Use the
already-verified BOTH directions of parity-square for this particular
network, after identifying the actual odd Taylor sum with it.
No reflection by ordinary restriction on arbitrary cochains is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators




open HigherReconstruction.OddRoof.Taylor.Prism (MC atOne oddPoint)

theorem printedCFOriginalOddStarMC31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (h : Stokes.Configuration.Unsuspend.PropositionA5 A o P)
    (f : MvPowerSeries I k) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    MC P .fixed (W:ℤ) (atOne P (j:=.fixed) (M:=(W:ℤ)) (p:=1)
      ⟨printedCFOriginalOddPointRow31 A o P hW f,printedCFOriginalOddPointAdic31 A o P hW h3 f hf⟩) := by
  rw [printedCFOriginalOddStarSamePoint31]
  apply (Stage.paired_square P (((Cubic.selected A o P).geometry.family P).actual f) large).mp
  exact Stokes.Configuration.Unsuspend.all_mc h h3 f hf

#print axioms printedCFOriginalOddStarMC31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
