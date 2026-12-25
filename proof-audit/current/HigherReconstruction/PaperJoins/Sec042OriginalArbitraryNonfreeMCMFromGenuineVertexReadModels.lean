import HigherReconstruction.PaperJoins.Sec042ActualArbitraryMCMSelectedLiteralRightAndSite
import HigherReconstruction.PaperJoins.Sec042ArbitraryOriginalMoritaPathSameRawFlags
import HigherReconstruction.PaperJoins.Sec042ActualPathModelsFromIndependentNativeVertices

/-! Proposition 4.2 in the original arbitrary-dimensional nonfree MCM
scope, no domain or three-dimensional assumption. The input is the one
original dg Morita path of the actual derived quotients. Change only its
auxiliary raw-triangle flags, then construct the localizations at its
actual intermediate vertices by the uniform named native quotient and
Karoubi laws. At a genuine intermediate model the exact coordinate read
via its table embedding suffices; literal equality of the entire World
to any newly chosen native display is not required. The endpoint Booth maps are constructed from each actual
free column and a single named Keller model on the same original source.
Buchweitz full faithfulness and Takahashi thick-support classification are
explicit literature inputs at these constructed sites; no supported
equivalence, already-localized p.Models, or independent ring isomorphism
is supplied. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Periodic.Cat Periodic.Cat.DG PrimeGrowth.Hypersurface
open HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.PeifferBar.Adjoined.Modifying
open Characteristic.K.HExt.Polar
open BRTV BRTV.Fibre BRTV.Source.Raw
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic
open HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet
open PointRecovery.Morita PointRecovery.Morita.Hoch
attribute [local instance] Original.add Original.mod Original.finite
  Common.add Common.mod Common.finite
variable {I J k R U M N : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [Algebra k R] [IsLocalRing R]
  [CommRing U] [Algebra k U] [IsLocalRing U]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [AddCommGroup N] [Module U N] [Module k N] [IsScalarTower k U N] [Module.Finite U N]
  {E : Equation k I R} {F : Equation k J U}
  {K : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k} {m : Morse k}
variable (frame : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))

open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes Motion.Stokes.Configuration
open OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem originalProposition42ExactArbitraryMCMFromGenuineVertexReadModels
    (non : ¬ Module.Free R M) (non' : ¬ Module.Free U N)
    {i j : ℕ} (di : Dimension R i) (dj : Dimension U j)
    (base : Depth.AtLeast R R i) (base' : Depth.AtLeast U U j)
    (cm : Depth.AtLeast R M i) (cm' : Depth.AtLeast U N j)
    (rightA : NativeSelectedLiteralKellerRightData42 k R M K frame)
    (rightB : NativeSelectedLiteralKellerRightData42 k U N K frame)
    (p : Cat.Path (K.perf (full ((C R M).data k))) (K.perf (full ((C U N).data k))))
    (mid : ∀ T, Cat.Path.NativePathJunction42 p.selectInitialRawFlags42 T →
      Nonempty (DG.NativeActualIntrinsicVertex42 T))
    (pub : PublishedPhysicalDGUniversal85 k)
    (fib : NativeKellerPhysicalFibrancyRead85 k frame)
    (hDrPre : DG.Drinfeld34PretriangulationOnActualWord85 k)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31.CW93PublishedFiniteStatement31 k R) (hCW' : HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31.CW93PublishedFiniteStatement31 k U)
    (hStacks : Fibre.NativeDepthSingletonExtendStacks090R31 (P k I))
    (hStacks' : Fibre.NativeDepthSingletonExtendStacks090R31 (P k J))
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} k,
      Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} k,
      Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} k) (Kl : OrdinaryKellerGraphLaw31.{0,0,1} k)
    (Kperfect : KellerActualRepGeneratesOrdinaryRestriction25.{0,0} k)
    (h7 : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31
      (E.orderA5 m))
    (ch : Moser.AffineZariski.ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{0,0} k) (crossing : Crossing.{0,0} k)
    (period : Hyperbolic.Periodicity k)
    (takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) (Fintype.card I - 1))
    (takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=U) (Fintype.card J - 1)) :
    let a := rightA.site E m hNamed hCW hStacks pub fib non
    let b := rightB.site F m hNamed hCW' hStacks' pub fib non'
    ∀ (u : AllCM.Buchweitz a.sg a.Γ i) (v : AllCM.Buchweitz b.sg b.Γ j),
      AllCM.Classification u.C → AllCM.Classification v.C →
    let D := Classical.choice (cfCommonCoefficientField_exists31 k ℝ)
    letI : CharZero D.L := cfCommonCoefficientField_charZero31 D
    ∀ (_unique : Uniqueness.{0,0} D.L)
      (_cos : Graph.COS41.{0,0} D.L)
      (_drNative : ActualNativeDRPiZeroInput31 D.L (E.split m).residual),
    Nonempty (OnPerfect (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31.actualSYReferenceSingularity31 k (R:=R)).supported
      (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31.actualSYReferenceSingularity31 k (R:=U)).supported) ∧
    (∃ r s : ℕ, min r s = 0 ∧ Nonempty (rings E.F r ≃ₐ[k] rings F.F s)) ∧
    (i = j → Nonempty (R ≃ₐ[k] U)) := by
  intro a b u v tak tak'
  let p₀ : Cat.Path (K.selectInitialSourceRawFlags85.perf (full ((C R M).data k)))
      (K.selectInitialSourceRawFlags85.perf (full ((C U N).data k))) :=
    p.selectInitialRawFlags42
  have ha := DG.actualInitialKellerIntrinsicVertexRead42
    K (full ((C R M).data k)) rightA.selectedQuotient
  have hb := DG.actualInitialKellerIntrinsicVertexRead42
    K (full ((C U N).data k)) rightB.selectedQuotient
  have loc := Cat.Path.actualPathModelsFromIndependentNativeVertices42 p₀
    (K.selectInitialSourceRawFlags85.model (full ((C R M).data k)))
    (K.selectInitialSourceRawFlags85.model (full ((C U N).data k)))
    ha hb hNamed hDrPre pub mid
  exact originalProposition42ActualArbitraryMCMViaNativeDR
    (K:=K.selectInitialSourceRawFlags85) a b non non' di dj base base' cm cm'
    u v tak tak'
    (rightA.siteNonpositive E m hNamed hCW hStacks pub fib non i)
    (rightB.siteNonpositive F m hNamed hCW' hStacks' pub fib non' j)
    p₀ loc hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect
    h7 ch nul ex crossing period takE takF

#print axioms originalProposition42ExactArbitraryMCMFromGenuineVertexReadModels
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
