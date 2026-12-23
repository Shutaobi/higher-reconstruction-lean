import HigherReconstruction.PaperJoins.Sec081D5OriginalHcOneSideOn
import HigherReconstruction.PaperJoins.Sec043OriginalDgFromItsGoodQuotient
import HigherReconstruction.D5GeoKernelFinal
import HigherReconstruction.D5GeoMeasuredSource

/-! The D5 corollary on two actual one-sided singularity realizations. Neither an
orbit comparison, an unmarked derived zigzag, a global ReadPoint-to-contact
implication nor a native COS envelope is a premise. -/
noncomputable section
set_option autoImplicit false
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.MarkedData
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic HigherReconstruction.FiniteQuotient
open HigherReconstruction.PeifferBar HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.PeifferBar.Adjoined.Modifying
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open GenericDoubleRoot Singular Transfer Transfer.GeometryMap Transfer.GeometryMap.Reduction
open Ordered Odd ResidueDual ResidueDual.Series ResidueDual.Node.Chart

attribute [local instance] Ordered.scalars tower
attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.scalars local_ring
  HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth
attribute [local instance] addM baseM vecM scalars ambient compatible finiteM nonzeroM no_free
attribute [local instance] MarkedData.addA MarkedData.modA MarkedData.ring MarkedData.alg
attribute [local instance] complete Adjoined.neActual Corner.finite Series.isLocal Series.isNoetherian
attribute [local instance] First.four isDomain
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000
open HigherReconstruction.FiniteQuotient
open HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.HExt.Polar
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow
universe z

variable {K : Type} [Field K] [CharZero K] {c d : K}
  [Fact (Height.Serre (Formal.S K))]
  {T : MarkedData c} {S : MarkedData d} {base : Block.RootCondition K}
  (a : T.Side base) (b : S.Side base)
  {B : Cat.Perfect.{0,1} K} {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} K}
  (G : Geometric B a.nccr) (G' : Geometric B b.nccr)
  (p : Models (First.germ c) G.sg G.Γ) (q : Models (First.germ d) G'.sg G'.Γ)
  (m : Morse K)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3800000 in
theorem originalHcAllOrdinaryMarkingsSeparate85
    (nA : p.Normalization m) (nB : q.Normalization m)
    (pa : ((First.germ c).split m).normalized.chart.Presentation P)
    (pb : ((First.germ d).split m).normalized.chart.Presentation P)
    (ba : Tak.Buchweitz G.sg G.Γ) (bb : Tak.Buchweitz G'.sg G'.Γ)
    (fa : G.sg.G.Fill) (fb : G'.sg.G.Fill)
    (ta : Tak.Theorem66 ba.C) (tb : Tak.Theorem66 bb.C)
    (va : HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Koszul
      (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ofEquiv
        (First.germ c).coords) p.singular)
    (vb : HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Koszul
      (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ofEquiv
        (First.germ d).coords) q.singular)
    (literature : ordinaryCOSForSameModel43 a.nccr.transfer.M a.nccr.transfer.m)
    {L k' : Type} [Field L] [CharZero L] [Field k'] [CharZero k']
    {Z : Type z} [Field Z] [LinearOrder Z] (μ : Star.Analytic Z L) (σ : L →+* k')
    (tools : First.Measured (k':=k') c m μ)
    {F : Type} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : _root_.HigherReconstruction.D5Contact.Formal.Geometry.Simples.CB F)
    (euler : _root_.HigherReconstruction.D5Contact.Formal.Geometry.Simples.CBK F) (ne : c ≠ d)
    {R : Type} [Ring R] [Algebra K R] (D : Pack K R)
    (α : T.Ordinary ≃ₐ[K] R) (δ : S.Ordinary ≃ₐ[K] R) :
    a.Same b ∧
    (∀ γ : T.Ordinary ≃ₐ[K] R, a.orbit D α = a.orbit D γ) ∧
    (∀ γ : S.Ordinary ≃ₐ[K] R, b.orbit D δ = b.orbit D γ) ∧
    Disjoint (a.orbit D α) (b.orbit D δ) ∧
    (∀ β : R ≃ₐ[K] R, First.move D β (a.line D α) ≠ b.line D δ) ∧
    IsEmpty (COS.Zigzag T.Q S.Q) := by
  let x := originalHcOneSideOn22 a G p m nA pa ba fa ta va
  let y := originalHcOneSideOn22 b G' q m nB pb bb fb tb vb
  obtain ⟨U,BU,rho,adj,mate,uq⟩ := literature
  obtain ⟨V,t,J,mt,qh⟩ := originalCOS35OfOrdinaryNormalizedAdjunction43
    a.nccr.transfer.M a.nccr.transfer.m U BU rho adj mate uq
  have unit := hasEnvelope_of_COS35_sameModel43 a.nccr.transfer.M a.nccr.transfer.m V t J mt qh
  exact x.last_corollary y unit D α δ inj roots cb euler
    (First.Measured.reflect (σ:=σ) (p:=tools)) ne

#print axioms originalHcAllOrdinaryMarkingsSeparate85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.MarkedData
end
