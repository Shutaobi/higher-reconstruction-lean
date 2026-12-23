import HigherReconstruction.D5GeoKernelLine
import HigherReconstruction.PaperJoins.Sec053OriginalLHTernaryPeifferClass

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open HHPrimitive PeifferLinear PeifferBridge TwoTerm ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian
universe u

/-- Ordinary HH³ of the actual coefficient, not just the auxiliary kappa quotient.
The minus on the chosen ternary is removed only after taking its cyclic submodule. -/
theorem ordinaryLineOfOwnF85 {k Λ D : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))
    (P : Parameter k W.words.fragment.H0 D) {s : (balanced W).Choice}
    (p : Coefficients (balanced W) s P.actions) (t : (balanced W).Choice) :
    P.canonicalCyclic (p.cycle t) = P.canonicalCyclic (originalLHActualTernaryCycle53 W F p) := by
  let u := originalLHPeifferChoice53 W F
  have hc : originalLHActualTernaryCycle53 W F p = -(p.cycle u) := by
    apply Subtype.ext
    funext a b c
    exact originalLHTernary_eq_own_cocycle53 W F p a b c
  have rd (m : P.actions.cycles) :
      FixedPhi.Ordinary.three P.actions '' P.canonicalCyclic m =
        FixedPhi.cyclic (Subring.center D) (P.actions.kappa m) :=
    FixedPhi.Ordinary.three_image (a:=P.actions)
      (FixedPhi.Ordinary.classOf P.actions 3 (FixedPhi.Ordinary.fromCycle P.actions m))
  have signed : FixedPhi.cyclic (Subring.center D) (P.actions.kappa (p.cycle t)) =
      FixedPhi.cyclic (Subring.center D) (P.actions.kappa (-(p.cycle u))) :=
    p.cyclic_transfer (TwoTerm.canonical p u).toTransfer t
  apply Set.image_injective.mpr (FixedPhi.Ordinary.three P.actions).injective
  exact (rd _).trans (signed.trans ((congrArg
    (fun m : P.actions.cycles => FixedPhi.cyclic (Subring.center D) (P.actions.kappa m))
    hc.symm).trans (rd _).symm))

end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress

namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Moment
namespace Disk
open GenericDoubleRoot Singular Ordered Odd ResidueDual ResidueDual.Series
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Transfer Fibre.MF
open FiniteQuotient Transfer.GeometryMap Transfer.GeometryMap.Reduction
open PeifferBar PeifferBar.Adjoined PeifferBar.Adjoined.MinimalIngress
attribute [local instance] Ordered.scalars tower
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] Fibre.MF.scalars local_ring noeth
attribute [local instance] MarkedData.addM MarkedData.baseM MarkedData.vecM MarkedData.scalars
  MarkedData.ambient MarkedData.compatible MarkedData.addA MarkedData.modA MarkedData.ring MarkedData.alg
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg Exhibit.ring Exhibit.alg
universe u
variable {K : Type u} [Field K] [CharZero K] {c : K}

namespace MarkedData
attribute [local instance] complete finiteM nonzeroM no_free Adjoined.neActual
  Corner.finite Series.isLocal Series.isNoetherian
open FiniteQuotient.Standard PeifferLinear PeifferBridge TwoTerm
namespace Side
set_option maxRecDepth 20000 in
set_option synthInstance.maxHeartbeats 420000 in
set_option maxHeartbeats 5200000 in
/-- The quantifiers are those of the actual one-side line: the same T.W, the
given labeling α, and a minimal F on T.W. In particular this is an equality
of sets in the common ordinary HH³, not an equality of two raw cocycles. -/
theorem line_eq_own_normalized_ternary85
    {T : MarkedData c} {base : Block.RootCondition K} (a : T.Side base)
    {R : Type u} [Ring R] [Algebra K R] (D : Pack K R) (α : T.Ordinary ≃ₐ[K] R)
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 T.W)) :
    (a.line D α : Set (FixedPhi.Ordinary.HH D.chart.actions 3)) =
      (T.markedPack base).chart.phiStar D.chart α 3 ''
        (T.markedPack base).chart.canonicalCyclic
          (originalLHActualTernaryCycle53 T.W F
            (a.coefficient T.sectionChoice).coefficients) := by
  let P := (T.markedPack base).chart
  let p := (a.coefficient T.sectionChoice).coefficients
  have h := ordinaryLineOfOwnF85 T.W F P p T.sectionChoice
  exact (a.initial D α).trans (congrArg
    (fun X : Set (FixedPhi.Ordinary.HH P.actions 3) => P.phiStar D.chart α 3 '' X) h)

#print axioms line_eq_own_normalized_ternary85
end Side
end MarkedData
end Disk
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
end
