import HigherReconstruction.D5GeoRankTangent
import HigherReconstruction.D5GeoRankActual

/-! Every formal split of the actual H_c is in the one-square branch.
The proof uses the explicit mod m³ calculation, not the dimension of
the hypersurface ring or a choice made by a splitting algorithm. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open ResidueDual.Node.Chart Moment.Transfer Characteristic.K.HExt.Polar
attribute [local instance] local_ring noeth four
variable {K : Type} [Field K] [CharZero K] (c : K)
set_option maxHeartbeats 2200000
set_option maxRecDepth 9600
set_option synthInstance.maxHeartbeats 230000

open MvPowerSeries

/-- A check on the actual 1-jet. Under the same formal coordinate
change used for the recovered point, x goes to the single square
axis up to one sign and a term in the square of the maximal ideal. -/
theorem square_axis (M : Morse K) :
    let E := (germ c).move M
    ∃ j, ((germ c).split M).normalized.o = some j ∧
      (E (X V.x) - X j ∈ IsLocalRing.maximalIdeal (S K)^2 ∨
       E (X V.x) + X j ∈ IsLocalRing.maximalIdeal (S K)^2) :=
  RankOne.axis ((germ c).split M)
    (pow_le_pow_left' (ordinary_le K) 3 (QuotientLift.H_c_mod_three c))
    ((germ c).move M) ((germ c).moved M)

end First
end HigherReconstruction.D5Contact.Formal.Geometry
