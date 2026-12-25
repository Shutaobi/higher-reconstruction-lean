import HigherReconstruction.PaperJoins.Sec053OriginalFixedPhiLiteralPsiCanonicalFullAndRingsChosenInitialKeller
import HigherReconstruction.PaperJoins.Sec053OriginalFixedPhiLiteralNativeGammaFullDual

/-! The true original theorem joins the same fixed-φ native Γ-dual
HH³ line iff with the ring and full dg singularity consequences.
No independent φ, coefficient model, or per(Q) extension is chosen
for the consequence. The same named selected initial K and the actual
A and B supply both directions and the canonical outputs. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone CechSupport CechSupport.Lift.OriginalReductionPC
open HHBarMap HHBarMap.DGSide MinimalIngress Periodic
open HigherReconstruction.OriginalFiniteTorPC
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]
variable {R' N : Type} [CommRing R'] [Algebra k R']
    [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R']
    [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    [IsAdicComplete (maximalIdeal R') R'] (B : Order k R' N)
    [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]

open ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow OneWidth PointRecovery.Morita PointRecovery.Morita.Hoch
variable [CharZero k] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {E : Equation k I R} {E' : Equation k J R'} {K : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k} {m : Morse k}
open BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic DiagonalDGA Axis.MatrixBar.FirstJet
open BRTV.Source.Raw
open Periodic.Cat Periodic.Cat.DG HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.PeifferBar.Adjoined.Modifying
variable (frame : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The literal full intrinsic Γ_J-dual HH³ line of each same Order,
transported by the specified ordinary φ. The packed two reads are
the already established same-chart native and literal coefficient maps. -/
def originalFixedPhiNativeGammaLineEquality53
    (phi : (C R M).A k ≃ₐ[k] (C R' N).A k)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (lh : Anchor.Local.LHInput k) : Prop :=
  letI := A.active
  letI := B.active
  let FA := originalPeifferLHFibre51 ((C R M).data k) lh
  let FB := originalPeifferLHFibre51 ((C R' N).data k) lh
  let X := originalOrdinaryCentralK53 A aAR aLD FA
  let Y := originalOrdinaryCentralK53 B bAR bLD FB
  let L := original53SameOrderHHTwoReads A
  let Rr := original53SameOrderHHTwoReads B
  let F := A.pack.chart
  let G := B.pack.chart
  let a := actual (T:=R) (M:=M) k
  let b := actual (T:=R') (M:=N) k
  actualHHMarkedImageCondition53 L.mark Rr.mark
    ((F.reindex a).phiStar (G.reindex b) phi 3) L.native Rr.native X Y

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem originalTheorem53ExactNativeGammaIffAndRingsFromNamedInitialKeller
    (phi : (C R M).A k ≃ₐ[k] (C R' N).A k)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (iw : NCCR.IW.Criterion k)
    (lh : Anchor.Local.LHInput k) (bcl : NCCR.BCL.NativeBCL k)
    (torA : letI := A.active
      actualTorReadAtFibre53 A (originalPeifferLHFibre51 ((C R M).data k) lh))
    (torB : letI := B.active
      actualTorReadAtFibre53 B (originalPeifferLHFibre51 ((C R' N).data k) lh))
    (cos : letI := A.active
      let F := originalPeifferLHFibre51 ((C R M).data k) lh
      originalCOS35At43 (originalPeifferMinimal51 ((C R M).data k) F) F.minimal.unary)
    (pub : PublishedPhysicalDGUniversal85 k)
    (fib : NativeKellerPhysicalFibrancyRead85 k frame)
    (rightA : nativeOriginalBoothKellerRightData53 A K frame)
    (rightB : nativeOriginalBoothKellerRightData53 B K frame)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : CW93PublishedFiniteStatement31 k R) (hCW' : CW93PublishedFiniteStatement31 k R')
    (hStacks : NativeDepthSingletonExtendStacks090R31 (P k I))
    (hStacks' : NativeDepthSingletonExtendStacks090R31 (P k J))
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} k,
      PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} k,
      PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} k)
    (Kl : OrdinaryKellerGraphLaw31.{0,0,1} k)
    (Kperfect : KellerActualRepGeneratesOrdinaryRestriction25.{0,0} k)
    (h7 : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31
      (E.orderA5 m))
    (ch : Moser.AffineZariski.ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{0,0} k) (crossing : Crossing.{0,0} k)
    (period : Hyperbolic.Periodicity k)
    (takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) (Fintype.card I - 1))
    (takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R') (Fintype.card J - 1)) :
    let rA := nativeOriginalBoothLiteralRightFromChosenKeller53 A K frame
      rightA E hNamed hCW hStacks pub fib
    let rB := nativeOriginalBoothLiteralRightFromChosenKeller53 B K frame
      rightB E' hNamed hCW' hStacks' pub fib
    let sa := rA.site E m hNamed hCW hStacks
    let sb := rB.site E' m hNamed hCW' hStacks'
    let condition := originalFixedPhiNativeGammaLineEquality53
      A B phi aAR aLD bAR bLD lh
    let CF := Classical.choice (cfCommonCoefficientField_exists31 k ℝ)
    letI : CharZero CF.L := cfCommonCoefficientField_charZero31 CF
    ((∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      ∀ x, fullH0 ((C R' N).data k) (z.equiv 0 x) =
        phi (fullH0 ((C R M).data k) x)) ↔ condition) ∧
    (∀ (_unique : Uniqueness.{0,0} CF.L) (_graph : Graph.COS41.{0,0} CF.L)
      (_nativeDR : ActualNativeDRPiZeroInput31 CF.L (E.split m).residual),
      condition →
      ∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
        (∀ x, fullH0 ((C R' N).data k) (z.equiv 0 x) =
          phi (fullH0 ((C R M).data k) x)) ∧
        Nonempty (_root_.HigherReconstruction.Periodic.Cat.Path sa.sg sb.sg) ∧
        Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=R)).model
          (actualSYReferenceSingularity31 k (R:=R')).model) ∧
        Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=R)).supported
          (actualSYReferenceSingularity31 k (R:=R')).supported) ∧
        Characteristic.K.HExt.Polar.Contact E.F E'.F ∧ Nonempty (R ≃ₐ[k] R')) := by
  refine ⟨?_, ?_⟩
  · exact originalFixedPhiLiteralNativeGammaFullDual53 A B phi
      aAR aLD bAR bLD (A.finite_length iw) (B.finite_length iw)
      (FiniteQuotient.Recognition.rootCondition nul) lh bcl torA torB cos
  · exact originalFixedPhiLiteralPsiCanonicalFullAndRingsFromChosenInitialKeller53
      (E:=E) (E':=E') (K:=K) (m:=m) A B frame phi
      aAR aLD bAR bLD iw lh bcl torA torB cos pub fib rightA rightB
      hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect h7 ch nul ex crossing
      period takE takF

#print axioms originalFixedPhiNativeGammaLineEquality53
#print axioms originalTheorem53ExactNativeGammaIffAndRingsFromNamedInitialKeller
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
