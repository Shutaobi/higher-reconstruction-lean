import HigherReconstruction.D5GeoKernelWitness
import HigherReconstruction.D5GeoKernelFinal
/-! A strict strengthening of failure of the fixed-marking test:
there is no *unmarked* dg path even on the first windows. The
coefficient bimodule and all graded products are identified before
the first Postnikov class is read. -/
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

private theorem no_label {k Λ Γ : Type} [Field k] [Ring Λ] [Ring Γ]
    [Algebra k Λ] [Algebra k Γ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (Z : HAdjoin.Data k Γ) [Nontrivial Z.words.fragment.H0]
    (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)
    {X : Type*}
    (ψ : X → LinearMap.ker (balanced W).bd → LinearMap.ker (balanced Z).bd)
    (ok : X → Prop) (v : ∃ g, ok g)
    (e : IsEmpty (COS.Zigzag (window W) (window Z))) :
    ∃ g, ok g ∧ IsEmpty (COS.Zigzag (window W) (window Z)) ∧
      ¬ windowBoth W Z φ (ψ g) :=
  v.elim fun g h => ⟨g,h,e,fun t => t.elim (fun p _ => e.false p)⟩

include x y cos in
theorem no_window
    (bridge : (First.germ c).ReadPoint (First.germ d) M →
      (First.germ c).ResidualContact (First.germ d) M) (ne : c ≠ d) :
    IsEmpty (COS.Zigzag (window T.W) (window S.W)) := by
  let D := diskPack (0 : K)
  exact ⟨fun z => ne (x.orbit_separates y cos D (T.α base) (S.α base) bridge
    ((a.orbit_first b D (T.α base) (S.α base)).mpr ⟨z⟩))⟩

include x y cos in
theorem failure (same : a.Same b)
    (bridge : (First.germ c).ReadPoint (First.germ d) M →
      (First.germ c).ResidualContact (First.germ d) M) (ne : c ≠ d) :
    ∃ g, a.Witness b g ∧
      IsEmpty (COS.Zigzag (window T.W) (window S.W)) ∧
      ¬ windowBoth T.W S.W ((T.α base).trans (S.α base).symm)
        (BarRead.moveOdd T.W S.W g) :=
  no_label T.W S.W ((T.α base).trans (S.α base).symm)
    (X := Graded T.Q S.Q) (fun g z => BarRead.moveOdd T.W S.W g z)
    (a.Witness b) (a.witness b same) (x.no_window y cos bridge ne)

end On
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
