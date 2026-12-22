import HigherReconstruction.JOConjugate
import HigherReconstruction.HHBarCFActual

/-!
# The same normalized potential and cubic basis on each side
-/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
universe z
variable {K : Type z} [Field K] {k I J : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (G : Geometry K k) (T : Palette k I) (R : Palette k J)
  (L : Unary.Strict (evenWeights k I) (evenWeights k J))
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 7600



include L in
/-- Transport the law on all words, at every coefficient series. In
particular the graph comparison is not tested at one preferred f. -/
theorem every_square (s : (G.family T).A4) (g : MvPowerSeries J k) :
    let y := operations R ((G.family R).actual g) false
    (insertionBar (wt false R.g) y).comp (insertionBar (wt false R.g) y) = 0 :=
  G.reflect_operation T R L g ((G.family T).squares s (normalized L g) false)

/-- Before Smith normalization the graph's potential has a minus sign,
after adjustment it is the actual input series. This holds also for the
left normalized input; no identification is made with g by itself. -/
theorem read_signs {g : MvPowerSeries J k}
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3) :
    let u := normalized L g
    let a := ((G.family T).actual u).m
    let b := ((G.family R).actual g).m
    u ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3 ∧ Polar.Contact u g ∧
    (T.Potential a (-u) ∧ T.Potential (Smith.adjust T.g a) u) ∧
    (R.Potential b (-g) ∧ R.Potential (Smith.adjust R.g b) g) :=
  ⟨normalized_order L hg,normalized_contact L g,(G.family T).discs (normalized_order L hg),
    (G.family R).discs hg⟩

#print axioms every_square
#print axioms read_signs
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry

