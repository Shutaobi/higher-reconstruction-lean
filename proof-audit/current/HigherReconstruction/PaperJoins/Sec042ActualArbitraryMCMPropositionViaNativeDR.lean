import HigherReconstruction.PaperJoins.Sec042ActualArbitraryMCMMoritaCanonicalSupported
import HigherReconstruction.PaperJoins.Sec021OriginalFourConditionsWithNativeDRPiZero

/-! Original Proposition 4.2 at arbitrary dimension, with the same actual
derived quotient Morita path, original closed-point-supported dg category,
and actual hyperbolic stabilization of the two initial hypersurface rings. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Periodic.Cat Periodic.Cat.DG PrimeGrowth.Hypersurface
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
  {K : Cat.Perfect.{0,1} k} {m : Morse k}

open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes Motion.Stokes.Configuration
open OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 225000 in
/-- The closed-supported conclusion is the first component, the literal
one-sided hyperbolic stabilization of the original equations is the
second, and equal arbitrary dimensions recover the two original rings
without any stabilization. -/
theorem originalProposition42ActualArbitraryMCMViaNativeDR
    (a : BoothSite E M K m) (b : BoothSite F N K m)
    (non : ¬ Module.Free R M) (non' : ¬ Module.Free U N)
    {i j : ℕ} (di : Dimension R i) (dj : Dimension U j)
    (base : Depth.AtLeast R R i) (base' : Depth.AtLeast U U j)
    (cm : Depth.AtLeast R M i) (cm' : Depth.AtLeast U N j)
    (u : AllCM.Buchweitz a.sg a.Γ i) (v : AllCM.Buchweitz b.sg b.Γ j)
    (tak : AllCM.Classification u.C) (tak' : AllCM.Classification v.C)
    (booth : a.Nonpositive i) (booth' : b.Nonpositive j)
    (p : Cat.Path (K.perf (full ((C R M).data k))) (K.perf (full ((C U N).data k))))
    (loc : p.Models (K.model (full ((C R M).data k))) (K.model (full ((C U N).data k))))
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
    let D := Classical.choice (cfCommonCoefficientField_exists31 k ℝ)
    letI : CharZero D.L := cfCommonCoefficientField_charZero31 D
    ∀ (_unique : Uniqueness.{0,0} D.L)
      (_cos : Graph.COS41.{0,0} D.L)
      (_drNative : ActualNativeDRPiZeroInput31 D.L (E.split m).residual),
    Nonempty (OnPerfect (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31.actualSYReferenceSingularity31 k (R:=R)).supported
      (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31.actualSYReferenceSingularity31 k (R:=U)).supported) ∧
    (∃ r s : ℕ, min r s = 0 ∧ Nonempty (rings E.F r ≃ₐ[k] rings F.F s)) ∧
    (i = j → Nonempty (R ≃ₐ[k] U)) := by
  intro D unique cos drNative
  letI : CharZero D.L := cfCommonCoefficientField_charZero31 D
  have supp := originalArbitraryMCMMoritaToActualCanonicalSupported42
    a b non non' di dj base base' cm cm' u v tak tak' booth booth' p loc
    hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect
  have result := originalFourConditionsViaActualNativeDRPiZero21 E F m
    hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect h7 ch nul
    ex crossing period takE takF unique cos drNative
  refine ⟨supp, result.2.1.mp (result.1.mp supp), ?_⟩
  intro eq
  obtain ⟨_, _, iso⟩ := result.2.2.2.2.2.1 supp i di (eq.symm ▸ dj)
  exact iso

#print axioms originalProposition42ActualArbitraryMCMViaNativeDR
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
