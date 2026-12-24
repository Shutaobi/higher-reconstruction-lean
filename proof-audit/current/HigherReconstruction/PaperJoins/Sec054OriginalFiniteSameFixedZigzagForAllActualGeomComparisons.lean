-- Replace this import with the actual promoted V6 filename if the archive
-- uses a different module name. All other imports are existing formal modules.
import HigherReconstruction.PaperJoins.Sec053OriginalTwoNCCRsFixedPhiAndThreeDataFromActualTor
import HigherReconstruction.PaperJoins.Sec054FiniteOriginalCoefficientSingleton
import HigherReconstruction.PaperJoins.Sec053RingFromTwoActualBoothSitesGivenZigzag
import HigherReconstruction.PaperJoins.Sec053PublishedCOS35UnitSuppliesBasedSameModel
import HigherReconstruction.PaperJoins.Sec053ActualHomEquivalenceUsesDocumentedSingletonUnit
import HigherReconstruction.HHBCKAdjoin
import HigherReconstruction.HHBCKBCLStatement
import HigherReconstruction.NBCommon
import HigherReconstruction.IJIW

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone CechSupport
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite
open HHBarMap HHBarMap.DGSide MinimalIngress Periodic
open ResidueDual.Node.Chart OneCurve.Four FixedPhi.Ordinary

private theorem finiteSameMarkedImageFromTor54 {X Y : Type*} [Subsingleton Y]
    (f : X → Y) (p : Set X) (q : Set Y) (x : X) (y : Y)
    (hp : p = {x}) (hq : q = {y}) : f '' p = q := by
  rw [hp,hq,Set.image_singleton]
  exact congrArg (fun z : Y => ({z} : Set Y)) (Subsingleton.elim _ _)

variable {k R M : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M]
    [IsScalarTower k R M] [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]
variable {R' N : Type} [CommRing R'] [Algebra k R'] [IsLocalRing R']
    [IsNoetherianRing R'] [IsDomain R'] [AddCommGroup N] [Module R' N]
    [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    [IsAdicComplete (maximalIdeal R') R'] (B : Order k R' N)
    [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {E : Equation k I R} {E' : Equation k J R'} {K : Cat.Perfect.{0,1} k} {m : Morse k}
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow OneWidth
universe z
variable {kw : Type} [Field kw] [CharZero kw] {Zf : Type z} [Field Zf] [LinearOrder Zf]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 230000 in
/-- Finite case only. Choose one genuinely fixed-original-mark dg zigzag
*before* either geometric site or its nonpositive comparison has been
supplied. This is the additional quantifier-order independence from
Booth's algebraic geometry-period route. The same z supplies the later
full/closed paths, contact and actual base-ring isomorphism when those
two genuine geometric comparisons and the original chart/odd cases
are given. No fresh z, automorphic change of φcon, or nonfinite claim. -/
theorem originalFiniteFixedZigzagThenActualContact54
    {D D' : Type} [Ring D] [Ring D'] [Algebra k D] [Algebra k D']
    (γR : D ≃ₐ[k] Stable R M) (φcon : D ≃ₐ[k] D') (γU : D' ≃ₐ[k] Stable R' N)
    (hf : Module.Finite k D)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (iw : NCCR.IW.Criterion k) (roots : Block.RootCondition k)
    (lh : Anchor.Local.LHInput k) (bcl : NCCR.BCL.NativeBCL k)
    (torR : letI := A.active
      actualTorReadAtFibre53 A (originalPeifferLHFibre51 ((C R M).data k) lh))
    (torU : letI := B.active
      actualTorReadAtFibre53 B (originalPeifferLHFibre51 ((C R' N).data k) lh))
    (lit : letI := A.active
      let F := originalPeifferLHFibre51 ((C R M).data k) lh
      OneObjectSourceSlot.LiteratureAtThePoint53
        (originalPeifferMinimal51 ((C R M).data k) F) F.minimal.unary) :
    ∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      (∀ x, γU.symm ((actual (T:=R') (M:=N) k).symm
        (fullH0 ((C R' N).data k) (z.equiv 0 x))) =
          φcon (γR.symm ((actual (T:=R) (M:=M) k).symm
            (fullH0 ((C R M).data k) x)))) ∧
      ∀ (sa : BoothSite E M K m) (sb : BoothSite E' N K m)
        (_ha : ∀ i : ℤ, i ≤ 0 →
          Function.Bijective ((sa.src.f.thenMap (sa.arrow.endMap sa.Q)).onH i))
        (_hb : ∀ i : ℤ, i ≤ 0 →
          Function.Bijective ((sb.src.f.thenMap (sb.arrow.endMap sb.Q)).onH i))
        (_oa : Models.Classification E sa.sg sa.Γ)
        (_ob : Models.Classification E' sb.sg sb.Γ)
        {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k}
        (_cA : (E.split m).normalized.chart.Presentation P)
        (_cB : (E'.split m).normalized.chart.Presentation P)
        (μ : Star.Analytic Zf kw) (_Q : ResidueDual.Node.Chart.Core (k':=kw) k)
        (_ch : Moser.AffineZariski.ChevalleyOpen k) (_nul : Moser.InverseLimit.AffineNullstellensatz k)
        (_graph : Graph.COS41.{0,0} kw)
        (_dr : (E.split m).normalized.o.isSome = true →
          DRComponentInput kw (E.split m).normalized.residual)
        (_hA5 : Motion.Stokes.Configuration.A5 μ (E.orderA5 m) (E.paletteA5 m kw))
        (_dr' : DR22 (E.paletteA5 m kw) (E.orderA5 m) (width (E.split m).normalized.residual)),
      Nonempty (Cat.Path sa.sg sb.sg) ∧
      Nonempty (Cat.Path (Cat.closedWorld sa.sg (sa.Γ (R ⧸ maximalIdeal R)))
        (Cat.closedWorld sb.sg (sb.Γ (R' ⧸ maximalIdeal R')))) ∧
      Characteristic.K.HExt.Polar.Contact E.F E'.F ∧ Nonempty (R ≃ₐ[k] R') := by
  let φ := (γR.symm.trans φcon).trans γU
  letI : Module.Finite k (Stable R M) := (finite_change γR).mp hf
  letI : Module.Finite k (Stable R' N) := (finite_change (φcon.trans γU)).mp hf
  letI := A.active
  letI := B.active
  let W := (C R M).data k
  let V := (C R' N).data k
  let FA := originalPeifferLHFibre51 W lh
  let FB := originalPeifferLHFibre51 V lh
  let s := originalLHPeifferChoice53 W FA
  let r := originalLHPeifferChoice53 V FB
  letI : Subsingleton (HH B.pack.chart.actions 3) :=
    ordinaryHHZeroOfOmega54 B.pack.chart B.pack.chart.omega_zero
  have hKA : nativeStableK53 A aAR aLD s s = {0} :=
    (originalOrdinaryCentralK53_read A aAR aLD FA s s).symm.trans
      (originalTernaryLineFinite54 A aAR aLD FA)
  have hKB : nativeStableK53 B bAR bLD r r = {0} :=
    (originalOrdinaryCentralK53_read B bAR bLD FB r r).symm.trans
      (originalTernaryLineFinite54 B bAR bLD FB)
  have km : A.pack.chart.phiStar B.pack.chart φ 3 '' nativeStableK53 A aAR aLD s s =
      nativeStableK53 B bAR bLD r r :=
    finiteSameMarkedImageFromTor54 _ _ _ 0 0 hKA hKB
  obtain ⟨ff⟩ := NCCR.BCL.native_on_adjoin W bcl
  obtain ⟨gg⟩ := NCCR.BCL.native_on_adjoin V bcl
  have cos : ordinaryCOSForSameModel43 (originalPeifferMinimal51 W FA) FA.minimal.unary :=
    ordinaryCOSForSameModel_of_publishedUnit53
      (originalPeifferMinimal51 W FA) FA.minimal.unary
      (OneObjectPresentationPC.signedOrdinaryCOS35FromDocumentedUnit53
        (originalPeifferMinimal51 W FA) FA.minimal.unary lit)
  obtain ⟨z,hz⟩ := (originalFixedPhiOnTwoGivenNCCRsFromTor53 A B φ aAR aLD bAR bLD
    s s r r (A.finite_length iw) (B.finite_length iw) roots FA FB
    (NCCR.BCL.linear_restriction W ff) (NCCR.BCL.linear_restriction V gg)
    torR torU cos).mpr km
  refine ⟨z,?_,?_⟩
  · intro x
    have e := congrArg γU.symm (hz x)
    change _ = γU.symm (γU (φcon (γR.symm ((actual (T:=R) (M:=M) k).symm
      (fullH0 W x))))) at e
    exact e.trans (γU.symm_apply_apply _)
  · intro sa sb ha hb oa ob P cA cB μ Q ch nul graph dr hA5 dr'
    exact originalRingsOfTwoActualBoothSitesAndZigzag53 A B sa sb ha hb z
      oa ob cA cB μ Q ch nul graph dr hA5 dr' roots

#print axioms originalFiniteFixedZigzagThenActualContact54
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
