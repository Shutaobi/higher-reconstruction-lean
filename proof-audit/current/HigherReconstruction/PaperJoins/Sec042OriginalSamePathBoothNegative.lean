import HigherReconstruction.IWOrder

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series Fibre Fibre.Frame Odd
open HHBarMap HHBarMap.DGSide PeriodFold MF PeifferLinear PeifferBridge TwoTerm
universe u
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

namespace Order.Unmarked
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  {A : Order k R M} [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]
  [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M] {G : A.Model}

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem originalSamePathBoothNegative42 (i : A.Unmarked G) :
    letI := A.active
    ∃! δ : H (full ((C R M).data k)) (-2),
      (i.booth.xi.onH (-2) δ = cls i.L (-2) i.comparisons.period.x) ∧
      (i.booth.xi.onH (-2) δ =
        i.path.equiv (-2) ((Roll.classesE k G.F (i := -2) rfl).q (G.F.unity k))) := by
  letI := A.active
  have read : cls i.L (-2) i.comparisons.period.x =
      i.path.equiv (-2) ((Roll.classesE k G.F (i := -2) rfl).q (G.F.unity k)) := by
    change cls i.L (-2) (A.orbit G i.path).y = _
    exact A.negative G i.path
  have bij := i.booth.comparison (-2) (by decide)
  obtain ⟨δ, he⟩ := bij.surjective (cls i.L (-2) i.comparisons.period.x)
  refine ⟨δ, ⟨he, he.trans read⟩, ?_⟩
  intro δ' hδ'
  exact bij.injective (hδ'.1.trans he.symm)

#print axioms originalSamePathBoothNegative42
end Order.Unmarked
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
