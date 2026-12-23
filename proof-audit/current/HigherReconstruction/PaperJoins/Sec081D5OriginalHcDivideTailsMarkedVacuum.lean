import HigherReconstruction.D5GeoPointEquation
import HigherReconstruction.DiagonalBRTVInputs
import HigherReconstruction.DiagonalBRTVRegular

noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace HigherReconstruction.D5Contact.Formal.Geometry.First
open HigherReconstruction.DiagonalMixed HigherReconstruction.PointRecovery
open HigherReconstruction.Characteristic.K.HExt.Polar
open Moment.Transfer
attribute [local instance] four local_ring
variable {K : Type} [Field K] [CharZero K]

/-- The prescribed four tails, not a chosen decomposition of the potential. -/
theorem originalHcDivideTailsSplit22 (c : K) :
    Splits (germ c).F (fun i => OrdinaryFamilyJet.divideTail i (H_c c)) := by
  have u : (Finset.univ : Finset Formal.V) =
      ({Formal.V.t, Formal.V.y, Formal.V.z, Formal.V.x} : Finset Formal.V) := by
    ext j
    cases j <;> simp
  have ht : Formal.V.t ∉ ({Formal.V.y, Formal.V.z, Formal.V.x} : Finset Formal.V) := by decide
  have hy : Formal.V.y ∉ ({Formal.V.z, Formal.V.x} : Finset Formal.V) := by decide
  have hz : Formal.V.z ∉ ({Formal.V.x} : Finset Formal.V) := by decide
  change (∑ i : Formal.V, MvPowerSeries.X i * OrdinaryFamilyJet.divideTail i (H_c c)) = H_c c
  rw [u, Finset.sum_insert ht, Finset.sum_insert hy, Finset.sum_insert hz, Finset.sum_singleton]
  simpa only [add_assoc] using
    (OrdinaryFamilyJet.ordinary_coordinate_division (H_c c) (QuotientLift.H_c_constant_zero c)).symm

/-- PV (2.19) evaluated at the original four coordinates, with its module map
retained on the specified projection.  This is not a claim about an arbitrary
coherent-module projection or an ordinary isomorphism of its two modules. -/
theorem originalHcVacuumAtDivideTails22 (c : K) (Sg : BRTV.Singularity K (Local.BaseRing c))
    (pv : BRTV.Koszul (BRTV.Fibre.ofEquiv (germ c).coords) Sg) :
    Sg.model.dg.Invertible (Sg.coh.fromMap
      (M := BRTV.Fibre.cokernel (BRTV.Fibre.ofEquiv (germ c).coords)
        (HigherReconstruction.PointRecovery.point (originalHcDivideTailsSplit22 c)))
      (N := BRTV.Coh.residue (Local.BaseRing c))
      (BRTV.Fibre.comparison (BRTV.Fibre.ofEquiv (germ c).coords) (germ c).sing
        (originalHcDivideTailsSplit22 c))) :=
  pv (BRTV.parameters K Formal.V) (germ c).nz (germ c).sing
    (fun i => OrdinaryFamilyJet.divideTail i (H_c c)) (originalHcDivideTailsSplit22 c)

#print axioms originalHcDivideTailsSplit22
#print axioms originalHcVacuumAtDivideTails22
end HigherReconstruction.D5Contact.Formal.Geometry.First
end
