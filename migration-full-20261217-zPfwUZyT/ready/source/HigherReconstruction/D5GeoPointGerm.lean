import HigherReconstruction.HUBase
import HigherReconstruction.HVLocus
import HigherReconstruction.D5GeoFreeFamily
import HigherReconstruction.D5GeoAdjoinedLabel
import HigherReconstruction.PeifferOrdNCCR
import HigherReconstruction.D5GeoOrbitFixed
/-! Geometry required for the §5 tests is supplied for the very same
marked module, not a second NCCR reconstruction datum. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K]

open Ordered Odd ResidueDual ResidueDual.Series
attribute [local instance] Ordered.scalars tower

open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 980000
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
variable {c d : K} {A A' L L' : AlgebraDG K}



open HHPrimitive Simples Transfer Fibre.MF

open FiniteQuotient Transfer.GeometryMap Transfer.GeometryMap.Reduction
attribute [local instance] Fibre.MF.scalars local_ring noeth
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 800000
set_option maxRecDepth 6500

variable [CharZero K]

attribute [local instance] MarkedData.addM MarkedData.baseM MarkedData.vecM MarkedData.scalars MarkedData.ambient
  MarkedData.compatible MarkedData.addA MarkedData.modA MarkedData.ring MarkedData.alg

attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg
  Exhibit.ring Exhibit.alg
set_option maxHeartbeats 1600000

set_option maxHeartbeats 2400000


open PeifferBar PeifferBar.Adjoined
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000

namespace MarkedData
variable (T : MarkedData c)
open FiniteQuotient.Standard

theorem complete (c : K) : IsAdicComplete (IsLocalRing.maximalIdeal (Local.BaseRing c))
    (Local.BaseRing c) := by
  have h := Affine.complete_germ c
  rw [IsLocalRing.eq_maximalIdeal (Affine.germ_maximal c)] at h
  exact h

theorem domain (c : K) (serre : Height.Serre (S K)) : IsDomain (Local.BaseRing c) :=
  (Local.normal_of_serre c serre).1

theorem finiteM : Module.Finite (Local.BaseRing c) T.M :=
  T.regularity.1

theorem nonzeroM : Nontrivial T.M := by
  rcases subsingleton_or_nontrivial T.M with h|h
  · exact False.elim (T.regularity.2.1 (Module.Free.of_subsingleton _ _))
  · exact h

theorem no_free : IsEmpty (Corner (Local.BaseRing c) T.M) :=
  GeometryMap.no_free_family T.data.forget

attribute [local instance] complete finiteM nonzeroM no_free Adjoined.neActual
  Corner.finite Series.isLocal Series.isNoetherian

abbrev algebraic := OrdinaryNCCR T.W (Local.BaseRing c)

/-- The third-projectivity field is ordinary (not dg) and the finite
three-step resolution bound here is its consequence. -/
theorem resolution (a : T.algebraic) :
    ThreeBound (Local.BaseRing c) (Module.End (Local.BaseRing c)
      (Local.BaseRing c × T.M))ᵐᵒᵖ :=
  a.ordinary_resolution

variable [IsDomain (Local.BaseRing c)]

def singularLocus : Locus (Local.BaseRing c) T.M :=
  Reduction.locus T.regularity

end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
