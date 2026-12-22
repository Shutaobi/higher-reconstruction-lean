import HigherReconstruction.DiagonalSection31CFActualOddPointFiniteBandAt31
import HigherReconstruction.DiagonalSection31CFActualOriginalExprFixed31
import HigherReconstruction.OddRoofFlowDepth

/-! Literal equality of the two whole original odd scalar rows.
A missing odd output exponent is outside both native supports; the
argument does not identify arbitrary fixed cochains by restriction. -/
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



open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.OddRoof.Taylor.Prism (cutoff)
open scoped Classical


open HigherReconstruction.OddRoof.Taylor (Fixed chargeQ)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical

theorem printedCFOriginalOddGraphPointRow31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (f : MvPowerSeries I k) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) (m : ℕ) :
    let N := ((Cubic.selected A o P).geometry.family P).actual f
    (((Nat.factorial (m+1):k)⁻¹) • Grid.extend hW
      (printedCFOriginalGridTable31 A o P true)
      (List.replicate (m+1) (1,HigherReconstruction.OddRoof.DiscChart.Weight.source f))) =
      printedCFOriginalGraphLiftRow31 P N true m := by
  intro N
  let x : HigherReconstruction.ContactFormal.Series.Poly k I := HigherReconstruction.OddRoof.DiscChart.Weight.source f
  let s : k := (Nat.factorial (m+1):k)⁻¹
  let Y : Arrays P := s • Grid.extend hW (printedCFOriginalGridTable31 A o P true)
    (List.replicate (m+1) (1,x))
  have hY : Fixed Y := by
    have hx : x ∈ HigherReconstruction.OddRoof.DiscChart.Weight.Pos k I W 1 :=
      HigherReconstruction.OddRoof.DiscChart.Weight.space_mono
        (show (1:ℤ) ≤ (W:ℤ)-3 by omega) (scalar_depth h3 hf)
    have hb := Bound.repeat hx (m+1)
    have ht := printedCFOriginalOddGridExtendTail31 A o P hW hb
    have hs := ((HigherReconstruction.OddRoof.Taylor.Prism.tail P .fixed _ _ _).smul_mem s ht)
    exact HigherReconstruction.OddRoof.Taylor.mem_fixed.mp hs.1.2
  let L := printedCFOriginalGraphCountRow31 P N m
  have hG : Fixed (printedCFOriginalGraphLiftRow31 P N true m) :=
    HigherReconstruction.OddRoof.Taylor.lifted_fixed (printedCFOriginalGraphCountParity31 P N m)
  funext w
  apply Finsupp.ext
  intro z
  by_cases hParity : z.2%2 = charge true w%2
  · let t := (z.2-charge true w)/2
    have hz : (z.1,2*t+charge true w) = z := by
      apply Prod.ext
      · rfl
      · change 2*((z.2-charge true w)/2)+charge true w = z.2
        omega
    rw [← hz]
    exact printedCFActualOddPointFiniteBandAt31 A o P hW h3 f hf m w (z.1,t)
  · exact (printedCFOddFixedCoeffWrongParity31 hY w z hParity).trans
      (printedCFOddFixedCoeffWrongParity31 hG w z hParity).symm

#print axioms printedCFOriginalOddGraphPointRow31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
