import HigherReconstruction.D5GeoKernelRead
/-! The last corollary and its antecedent in a single statement.
The two inputs are individual geometric models; the sole read/contact
implication is separated out as the remaining §§2–3 link. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type} [Field K]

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
attribute [local instance] complete finiteM nonzeroM no_free Adjoined.neActual
  Corner.finite Series.isLocal Series.isNoetherian
open FiniteQuotient.Standard PeifferLinear PeifferBridge TwoTerm
variable (T : MarkedData c) (S : MarkedData d) (base : Block.RootCondition K)

open First ResidueDual.Node.Chart
attribute [local instance] First.four
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 430000

attribute [local instance] isDomain
variable {T S base} {M : Morse K} {B : Cat.Perfect.{0,1} K}
  {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} K}
  (a : T.Side base) (b : S.Side base)


namespace On
variable {a b} (x : On a M B P) (y : On b M B P)
  (cos : COS.HasEnvelope a.nccr.transfer.M a.nccr.transfer.m)
  {R : Type} [Ring R] [Algebra K R] (D : Pack K R)
  (α : T.Ordinary ≃ₐ[K] R) (δ : S.Ordinary ≃ₐ[K] R)

include x y cos in
theorem last_corollary {F : Type} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F)
    (bridge : (First.germ c).ReadPoint (First.germ d) M →
      (First.germ c).ResidualContact (First.germ d) M) (ne : c ≠ d) :
    a.Same b ∧
    (∀ γ : T.Ordinary ≃ₐ[K] R, a.orbit D α = a.orbit D γ) ∧
    (∀ γ : S.Ordinary ≃ₐ[K] R, b.orbit D δ = b.orbit D γ) ∧
    Disjoint (a.orbit D α) (b.orbit D δ) ∧
    (∀ β : R ≃ₐ[K] R, First.move D β (a.line D α) ≠ b.line D δ) ∧
    IsEmpty (COS.Zigzag T.Q S.Q) := by
  refine ⟨a.same b inj roots cb euler,a.orbit_eq D α,b.orbit_eq D δ,
    x.disjoint y cos D α δ bridge ne,?_,⟨fun z => ?_⟩⟩
  · exact fun β h => ne (x.orbit_separates y cos D α δ bridge ((First.family_eq D).mpr ⟨β,h⟩))
  · exact ne (x.orbit_separates y cos D α δ bridge ((a.orbit_path b cos D α δ).mpr ⟨z⟩))

include x y cos in
/-- If even one unmarked path existed, it would give an explicit failure
of the split read-to-contact implication, without appealing to that
implication as a hypothesis. -/
theorem obstruction_of_path (ne : c ≠ d) (p : COS.Zigzag T.Q S.Q) :
    (First.germ c).ReadPoint (First.germ d) M ∧
      ¬ (First.germ c).ResidualContact (First.germ d) M := by
  let F := diskPack (0 : K)
  exact x.contradiction_if_equal y cos F (T.α base) (S.α base) ne
    ((a.orbit_path b cos F (T.α base) (S.α base)).mpr ⟨p⟩)

end On
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
