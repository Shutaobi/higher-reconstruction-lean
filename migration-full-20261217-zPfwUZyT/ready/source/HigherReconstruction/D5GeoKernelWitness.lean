import HigherReconstruction.D5GeoKernelTransport
import HigherReconstruction.D5GeoKernelChart

/-! Record explicitly the degree -1 map and its two actions for the
individuals in the family. The comparison with the stable-Hom
identification is by the same central unit s as in the proof of the
odd-odd products. -/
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
attribute [local instance] complete finiteM nonzeroM no_free Adjoined.neActual
  Corner.finite Series.isLocal Series.isNoetherian
open FiniteQuotient.Standard PeifferLinear PeifferBridge TwoTerm
variable (T : MarkedData c) (S : MarkedData d) (base : Block.RootCondition K)

set_option maxHeartbeats 5200000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 420000


namespace Side
variable {T S base} (a : T.Side base) (b : S.Side base)

def Witness (g : Graded T.Q S.Q) : Prop :=
  let ψ := BarRead.moveOdd T.W S.W g
  let e := (T.α base).trans (S.α base).symm
  let U := T.showModel base a.path
  let V := S.showModel base b.path
  let f := T.duality base a.path a.ar a.ld
  let h := S.duality base b.path b.ar b.ld
  (∀ v, S.α base (fullH0 S.W (g.g 0 v)) = T.α base (fullH0 T.W v)) ∧
  (∀ z, BarRead.negative S.W (ψ z) = g.g (-1) (BarRead.negative T.W z)) ∧
  (∀ (σ : (balanced T.W).Choice) (τ : (balanced S.W).Choice) t z,
    ψ ((Kernel.actions σ).left t z) = (Kernel.actions τ).left (e t) (ψ z) ∧
    ψ ((Kernel.actions σ).right z t) = (Kernel.actions τ).right (ψ z) (e t)) ∧
  ∃ (w : U.period.Target) (w' : V.period.Target)
    (γ : U.period.Target ≃ₐ[K] V.period.Target) (s : (Quot d)ˣ)
    (p : PeriodFold.Pair a.nccr.booth b.nccr.booth U.period V.period U.label V.label
      (compare c d).iso),
    p.base = g ∧ U.Chosen w ∧ V.Chosen w' ∧
    (∀ i, γ (U.source.i i) = V.source.i ((compare c d).iso i)) ∧
    (∀ z, γ z ∈ V.source.B ↔ z ∈ U.source.B) ∧
    (∀ t, V.source.i s * t = t * V.source.i s) ∧
    (∀ z ∈ U.source.B, γ z = V.source.i s * (from_dualities f h).ψ z) ∧
    (∀ (t : ℤ) v, V.period.π t (p.whole.g t v) = γ (U.period.π t v)) ∧
    T.Agrees S base a.path b.path (T.canon base) (S.canon base) p ∧ Jets22.Detection c d ∧
    (∀ z, (b.readOdd (ψ z)).val = V.source.i s * (from_dualities f h).ψ (a.readOdd z).val) ∧
    (∀ z, p.whole.g 1 (BarRead.raised T.W a.nccr.booth U.period U.label z) =
      BarRead.raised S.W b.nccr.booth V.period V.label (ψ z))

theorem witness (same : a.Same b) : ∃ g, a.Witness b g := by
  obtain ⟨w,w',γ,s,p,u,v,ev,od,central,correct,square,label,marks,det⟩ := same
  refine ⟨p.base,label,BarRead.read_move T.W S.W p.base,?_,w,w',γ,s,p,rfl,u,v,ev,od,
    central,correct,square,marks,det,?_,BarRead.move_raised T.W S.W p⟩
  · exact fun σ τ t z =>
      ⟨BarRead.move_left T.W S.W p.base (T.α base) (S.α base) label σ τ t z,
       BarRead.move_right T.W S.W p.base (T.α base) (S.α base) label σ τ z t⟩
  · intro z
    exact (BarRead.move_folded T.W S.W p γ square z).symm.trans
      (correct (a.readOdd z).val (a.readOdd z).property)

end Side
end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
