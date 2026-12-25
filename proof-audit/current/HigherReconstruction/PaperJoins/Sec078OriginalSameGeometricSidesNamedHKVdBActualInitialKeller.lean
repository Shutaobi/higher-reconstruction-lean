import HigherReconstruction.PaperJoins.Sec078ActualTwoSidesNamedHKVdB78
import HigherReconstruction.PaperJoins.Sec078OriginalTwoBoothModelsToTrueSYCanonicalFour
import HigherReconstruction.PaperJoins.Sec021OriginalFourConditionsWithNativeDRPiZero
import HigherReconstruction.PaperJoins.Sec053GenericOrderSameInitialKNamedRightAdapter

/-! Corollary 7.8 uses the actual push modules on the very same pair of
geometric morphisms, not two unrelated NCCR inputs. The one original
finite/nonfinite branch zigzag from named marked HK/VdB input is sent
through the two sites constructed from the common initial native Keller
model. No independent Provides, arbitrary BoothSite, or old DR port. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
open AlgebraicGeometry CategoryTheory
open D5ActualAffine D5ActualAffine.OriginalCurveMark D5Contact.Formal.Geometry.Cech
open scoped ModuleCat.Algebra
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Series
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open ResidueDual.Node.Chart HHPrimitive.COS.OriginalZeroIngress
open HHBarMap HHBarMap.DGSide MinimalIngress Order.NoRollPC
variable {k : Type} [Field k] [CharZero k] {R U : CommRingCat.{0}}
  [Algebra k R] [Algebra k U] [IsDomain R] [IsDomain U]
  [IsLocalRing R] [IsLocalRing U] [IsNoetherianRing R] [IsNoetherianRing U]
  [IsAdicComplete (maximalIdeal R) R] [IsAdicComplete (maximalIdeal U) U]
  {X X' : Scheme.{0}} [CompactSpace X] [CompactSpace X'] (α : X ⟶ AlgebraicGeometry.Spec R) (β : X' ⟶ AlgebraicGeometry.Spec U)
  {T S : X.Modules} {T' S' : X'.Modules}
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {E : Equation k I R} {E' : Equation k J U}
  {K : Periodic.Cat.Perfect.{0,1} k} {m : Morse k}

variable (G : OriginalSameGeometricSide78 E α T S)
  (H : OriginalSameGeometricSide78 E' β T' S')

open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow OneWidth
open BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic
open DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Hoch
open Axis.MatrixBar.FirstJet
open BRTV.Source.Raw
open Periodic.Cat Periodic.Cat.DG
open HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.PeifferBar.Adjoined.Modifying
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
variable (frame : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))
open Motion Motion.Stokes Motion.Stokes.Configuration

attribute [local irreducible] OriginalSameGeometricSide78.evidence
attribute [local irreducible] OriginalSameGeometricSide78.ActualContraction

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 210000 in
theorem originalCorollary78FromNamedHKVdBAndChosenInitialKeller
    (φcon : G.ActualContraction ≃ₐ[k] H.ActualContraction)
    (t : IW223.{0}) (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (brown : ¬ Isolated R → Single.Listed k G.ActualContraction)
    (iw : NCCR.IW.Criterion k) (lh : Anchor.Local.LHInput k) (bcl : NCCR.BCL.NativeBCL k)
  (pub : PublishedPhysicalDGUniversal85 k)
  (fib : NativeKellerPhysicalFibrancyRead85 k frame)
  (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
  (hCW : CW93PublishedFiniteStatement31 k R) (hCW' : CW93PublishedFiniteStatement31 k U)
  (hStacks : NativeDepthSingletonExtendStacks090R31 (P k I))
  (hStacks' : NativeDepthSingletonExtendStacks090R31 (P k J))
  (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} k,
    Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} k,
    Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Ks : OrdinaryKellerGraphLaw31.{0,0,0} k) (Kl : OrdinaryKellerGraphLaw31.{0,0,1} k)
  (Kperfect : KellerActualRepGeneratesOrdinaryRestriction25.{0,0} k)
  (h7 : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31
    (E.orderA5 m))
  (ex : Kadeishvili.{0,0} k) (crossing : Crossing.{0,0} k)
  (period : Hyperbolic.Periodicity k)
  (takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) (Fintype.card I - 1))
  (takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=U) (Fintype.card J - 1)) :
  let XR := G.evidence
  let XU := H.evidence
  letI : Module.Finite R ((sections78 α).obj S) := XR.input.finite
  letI : Module.Finite U ((sections78 β).obj S') := XU.input.finite
  letI : IsEmpty (Corner R ((sections78 α).obj S)) := XR.input.noFree
  letI : IsEmpty (Corner U ((sections78 β).obj S')) := XU.input.noFree
  let A := XR.order t
  let B := XU.order t
  letI : Algebra k A.S := XR.input.coeff
  letI : IsScalarTower k A.S R := XR.input.base
  letI : Module A.S ((sections78 α).obj S) := XR.input.action
  letI : IsScalarTower A.S R ((sections78 α).obj S) := XR.input.tower
  letI : IsScalarTower k A.S ((sections78 α).obj S) := XR.input.scalar
  letI : Algebra k B.S := XU.input.coeff
  letI : IsScalarTower k B.S U := XU.input.base
  letI : Module B.S ((sections78 β).obj S') := XU.input.action
  letI : IsScalarTower B.S U ((sections78 β).obj S') := XU.input.tower
  letI : IsScalarTower k B.S ((sections78 β).obj S') := XU.input.scalar
  let CF := Classical.choice (cfCommonCoefficientField_exists31 k ℝ)
  letI : CharZero CF.L := cfCommonCoefficientField_charZero31 CF
  ∀ (_unique : Uniqueness.{0,0} CF.L)
    (_cos : Graph.COS41.{0,0} CF.L)
    (_nativeDR : ActualNativeDRPiZeroInput31 CF.L (E.split m).residual),
  (Isolated R → A.ARAt A.model) → (Isolated R → A.stacksAt) →
  (Isolated U → B.ARAt B.model) → (Isolated U → B.stacksAt) →
  nativeOriginalBoothKellerRightData53 A K frame →
  nativeOriginalBoothKellerRightData53 B K frame →
  (Isolated R →
    letI := A.active
    let W := (C R ((sections78 α).obj S)).data k
    let F := originalPeifferLHFibre51 W lh
    OneObjectSourceSlot.LiteratureAtThePoint53
      (originalPeifferMinimal51 W F) F.minimal.unary) →
  (¬ Isolated R →
    ∀ D : EndAugmented (k:=k) (N:=fun _ : Unit => ((sections78 α).obj S))
      (Blocks.oneBlock R ((sections78 α).obj S)),
    NamedHKVdBNative7565 XR.input.res D E) →
  (¬ Isolated U →
    ∀ D : EndAugmented (k:=k) (N:=fun _ : Unit => ((sections78 β).obj S'))
      (Blocks.oneBlock U ((sections78 β).obj S')),
    NamedHKVdBNative7565 XU.input.res D E') →
    ∃ _ : ActualOriginalMarkedZigzag78 α β G H φcon, Nonempty (R ≃ₐ[k] U) := by
  let XR := G.evidence
  let XU := H.evidence
  letI : Module.Finite R ((sections78 α).obj S) := XR.input.finite
  letI : Module.Finite U ((sections78 β).obj S') := XU.input.finite
  letI : IsEmpty (Corner R ((sections78 α).obj S)) := XR.input.noFree
  letI : IsEmpty (Corner U ((sections78 β).obj S')) := XU.input.noFree
  let A := XR.order t
  let B := XU.order t
  letI : Algebra k A.S := XR.input.coeff
  letI : IsScalarTower k A.S R := XR.input.base
  letI : Module A.S ((sections78 α).obj S) := XR.input.action
  letI : IsScalarTower A.S R ((sections78 α).obj S) := XR.input.tower
  letI : IsScalarTower k A.S ((sections78 α).obj S) := XR.input.scalar
  letI : Algebra k B.S := XU.input.coeff
  letI : IsScalarTower k B.S U := XU.input.base
  letI : Module B.S ((sections78 β).obj S') := XU.input.action
  letI : IsScalarTower B.S U ((sections78 β).obj S') := XU.input.tower
  letI : IsScalarTower k B.S ((sections78 β).obj S') := XU.input.scalar
  let CF := Classical.choice (cfCommonCoefficientField_exists31 k ℝ)
  letI : CharZero CF.L := cfCommonCoefficientField_charZero31 CF
  dsimp only
  intro unique cos nativeDR aAR aLD bAR bLD rightA rightB lit hkR hkU
  let rA := nativeOriginalBoothLiteralRightFromChosenKeller53 A K frame
    rightA E hNamed hCW hStacks pub fib
  let rB := nativeOriginalBoothLiteralRightFromChosenKeller53 B K frame
    rightB E' hNamed hCW' hStacks' pub fib
  let sa := rA.site E m hNamed hCW hStacks
  let sb := rB.site E' m hNamed hCW' hStacks'
  have ha := originalBooth646OnOriginalMCM53 A sa
    (rA.siteNonpositive E m hNamed hCW hStacks)
  have hb := originalBooth646OnOriginalMCM53 B sb
    (rB.siteNonpositive E' m hNamed hCW' hStacks')
  obtain ⟨cmp⟩ := actualTwoGeometricSidesOriginalZigzagFromNamedHKVdB78
    (E:=E) (E':=E') (K:=K.selectInitialSourceRawFlags85) (m:=m) α β G H φcon t ch nul brown iw lh bcl
    aAR aLD bAR bLD sa sb ha hb lit hkR hkU
  obtain ⟨route⟩ := originalTwoBoothSitesFullPathOfZigzag53 A B sa sb ha hb cmp.z
  let q := Four.Models.originalBoothFullPathToCanonicalWhole78 sa.original sb.original route
    hNamed hCW hCW' hStacks hStacks'
  have hq : Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=R)).model
    (actualSYReferenceSingularity31 k (R:=U)).model) := ⟨q⟩
  have all := originalFourConditionsViaActualNativeDRPiZero21
    E E' m hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect
    h7 ch nul ex crossing period takE takF (@unique) (@cos) nativeDR
  have supp := all.2.2.2.1.mp hq
  have rings := all.2.2.2.2.2.1 supp 3
    (PrimeGrowth.Hypersurface.three_chains.mpr A.dim)
    (PrimeGrowth.Hypersurface.three_chains.mpr B.dim)
  exact ⟨cmp,rings.2.2⟩

#print axioms originalCorollary78FromNamedHKVdBAndChosenInitialKeller
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
end
