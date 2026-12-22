import HigherReconstruction.JOContact
import HigherReconstruction.JOIndex
import HigherReconstruction.PeifferPureCFExtract

/-!
# Polarization of the actual target graph family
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
theorem second_law (s : (G.family T).A4) : (G.family R).A4 := by
  apply Graph.Angular.Family.polarized_of_cubic_squares
  intro g _
  exact ((G.family R).actual g).grade.square_even_reflect (G.every_square T R L s g)

theorem polarized_by_rank (card : Fintype.card I = Fintype.card J)
    (s : (G.family T).A4) : (G.family R).A4 :=
  G.second_law T R (Unary.Reindex.strict (Fintype.equivOfCardEq card) k) s

#print axioms second_law
#print axioms polarized_by_rank
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry

