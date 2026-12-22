import HigherReconstruction.D5GeoClosedPoint
import HigherReconstruction.FVGerm
import HigherReconstruction.GLTriple
import Mathlib.AlgebraicGeometry.Scheme

/-! Distinguish the actual completed closed point from the t=0
surface. The point is defined by the four-coordinate maximal ideal
of the completed target, and contracts to the actual original arc
origin under the given completion map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open Moment.Transfer GenericDoubleRoot Weyl Singular
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

def nativeActualCompletedClosedOrigin : PrimeSpectrum (Local.BaseRing c) :=
  ⟨maximal c, (germ_maximal c).isPrime⟩

def nativeActualArcClosedOrigin : PrimeSpectrum (Surface c) :=
  ⟨closed c, (closed_maximal c).isPrime⟩

theorem nativeActualCompletedClosedOrigin_comap_arc :
    PrimeSpectrum.comap (morphism c) (nativeActualCompletedClosedOrigin c) = nativeActualArcClosedOrigin c := by
  apply PrimeSpectrum.ext
  change (maximal c).comap (morphism c) = closed c
  rw [residue_max c, RingHom.comap_ker, residue_closed]

theorem nativeActualTime_mem_completedClosedOrigin :
    Local.time c ∈ (nativeActualCompletedClosedOrigin c).asIdeal := by
  letI := local_ring c
  change Local.time c ∈ maximal c
  rw [IsLocalRing.eq_maximalIdeal (germ_maximal c)]
  exact Local.in_maximal c _ List.mem_cons_self

def nativeActualCompletedResidueConstant : K →+* Local.BaseRing c :=
  (Ideal.Quotient.mk (Local.equation c)).comp MvPowerSeries.C

theorem nativeActualCompletedResidueConstant_read (k : K) :
    residue c (nativeActualCompletedResidueConstant c k) = k := by
  change residue c (Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.C k)) = k
  rw [residue_mk, MvPowerSeries.constantCoeff_C]

#print axioms nativeActualCompletedClosedOrigin_comap_arc
#print axioms nativeActualTime_mem_completedClosedOrigin
#print axioms nativeActualCompletedResidueConstant_read
end HigherReconstruction.D5ActualAffine
end
