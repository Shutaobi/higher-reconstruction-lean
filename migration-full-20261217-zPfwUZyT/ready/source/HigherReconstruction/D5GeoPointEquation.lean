import HigherReconstruction.D5GeoJetDetection
import HigherReconstruction.HUBase
import HigherReconstruction.PeifferContactEquation
/-! The actual germ of the manuscript, in its four variables, as an
input to formal splitting. Type 0 suffices here (the intended field is
ℂ); the obstruction and marked comparison results are universe-general.
The internal implication is proved without any read-to-contact premise. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open ResidueDual.Node.Chart
open Moment.Transfer
attribute [local instance] local_ring noeth
variable {K : Type} [Field K] [CharZero K] {c d : K}
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 190000

def four : Fintype Formal.V :=
  Fintype.ofList [.t,.y,.z,.x] (by intro i; cases i <;> simp)

attribute [local instance] four

theorem ordinary_le (K : Type) [Field K] :
    Singular.ordinary K ≤ IsLocalRing.maximalIdeal (S K) := by
  intro f hf
  change ¬IsUnit f
  rw [MvPowerSeries.isUnit_iff_constantCoeff,OrdinaryFamilyJet.const_zero_in_ordinary hf]
  exact not_isUnit_zero

def germ (c : K) : Equation K Formal.V (Local.BaseRing c) where
  F := H_c c
  nz := Local.H_nonzero c
  sing := pow_le_pow_left' (ordinary_le K) 2 (QuotientLift.H_c_in_m2 c)
  coords := AlgEquiv.refl

theorem identified (c : K) : (germ c).F = H_c c := rfl

variable [IsDomain (Local.BaseRing c)] [IsDomain (Local.BaseRing d)]

theorem read_distinguish (M : Morse K)
    (read : (germ c).ReadPoint (germ d) M)
    (roots : HHPrimitive.Block.RootCondition K)
    (contact : (germ c).ResidualContact (germ d) M) : c = d :=
  (Jets22.detect c d).completed.mp
    ((germ c).finish (germ d) M roots (Local.dimension c) (Local.dimension d) read contact).2.2

end First
end HigherReconstruction.D5Contact.Formal.Geometry
