import HigherReconstruction.PaperJoins.Sec085CanonicalOriginalSYLeftHalfNoTriangulationPorts
import HigherReconstruction.PaperJoins.Sec085ActualSYBoothStrictPsiRegularCohomologyRead
import HigherReconstruction.PaperJoins.Sec085LiteralWordBoothNonpositiveDirectChosenPsi
import HigherReconstruction.PaperJoins.Sec085BoothLowerJointSYMarkedQuotientAndRegularFunctor
import HigherReconstruction.PaperJoins.Sec085ActualOwnBoothCanonicalRegularAction

/-! The original Booth comparison uses one chosen literal Word map B
at the true right regular column. The source per(Q) realization extends
exactly the transported B, and the regular and nonpositive properties
are derived from that very same map. No independent h choice, no
separate canonical action, and no independent lower-site existence
are assumed here. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive HHPrimitive.COS HHBarMap.DGSide Periodic
open Periodic.Cat Periodic.Cat.DG
open FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic PointRecovery.Morita
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 300000
variable (k R M : Type) [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module k M] [IsScalarTower k R M] [Nontrivial ((C R M).A k)]
variable (Perf : Cat.Perfect.{0,1} k)
local notation "Dfull" => full (actualSYBoothSourceData85 k R M)
local notation "SΓ" => actualOriginalSYChosenFiniteModuleQuotient85 k R
variable (B : NativeLiteralWordBoothComparison85 k R M)
local notation "Ψ" => (B.transported)
local notation "Col" => FreeComponent.Column R M
local instance : Module.Finite R Col := ExactImage.finiteColumn R M
local notation "L" => actualSYBoothColumnLabel85 k R M

structure NativeActualBoothPerfectExtensionAtLiteralWord85 where
  u : ActualRegularBoothFunctorAtQuotient85 SΓ Perf M
  restriction : ∀ (n : ℤ) (z : COS.H Dfull n),
    u.column.transport n
      (u.F.atDeg u.Q u.Q n ((Perf.perf Dfull).B.cohom u.Q u.Q n (u.src.f.onH n z))) =
    (SΓ).Y.B.cohom L L n ((Ψ).onH n z)
  shifts : (Perf.perf Dfull).G.Shifts
  descent : Descends (Perf.perf Dfull).B (Perf.model Dfull).W
    (Perf.model Dfull).q (Perf.perf Dfull).G.Intrinsic
    ((SΓ).Y.B.full ((SΓ).Y.G.thickOf (u.f u.Q)))
  ext : ExtendsTo (Perf.model Dfull).W (Perf.model Dfull).Z.B
    (Perf.model Dfull).ι ((SΓ).Y.B.full ((SΓ).Y.G.thickOf (u.f u.Q)))

/-- Booth's named nonpositive comparison on this literal Word Ξ,
under the original complete-local Gorenstein hypersurface realization
and MCM dimension hypothesis. -/
def NativeActualLiteralBoothWordNonpositive85 : Prop :=
  PrimeGrowth.Hypersurface.Dimension R 3 → Depth.AtLeast R M 3 →
    ∀ n : ℤ, n ≤ 0 → Function.Bijective (B.onH n)

/-- The single chosen comparison, its exact extension and the named
property of that same comparison. No independent map is introduced. -/
structure ActualNativeBoothLiteralRightInput85 where
  literal : NativeLiteralWordBoothComparison85 k R M
  extension : NativeActualBoothPerfectExtensionAtLiteralWord85 k R M Perf literal
  psiNonpositive : NativeActualLiteralBoothWordNonpositive85 k R M literal

namespace NativeActualBoothPerfectExtensionAtLiteralWord85
variable {k R M Perf B}
variable (x : NativeActualBoothPerfectExtensionAtLiteralWord85 k R M Perf B)

omit [CharZero k] [IsNoetherianRing R] [IsDomain R] [Nontrivial ((C R M).A k)] in
theorem inducedNonpositive
    (h : ∀ n : ℤ, n≤0 → Function.Bijective ((Ψ).onH n))
    (n : ℤ) (hn : n≤0) :
    Function.Bijective ((x.u.src.f.thenMap (x.u.arrow.endMap x.u.Q)).onH n) := by
  let u := x.u
  let e := (((SΓ).Y.B.cohom (u.f u.Q) (u.f u.Q) n).toEquiv).trans (u.column.transport n)
  let q := ((SΓ).Y.B.cohom L L n).toEquiv
  let t := (u.src.f.thenMap (u.arrow.endMap u.Q)).onH n
  have he (z : COS.H Dfull n) : e (t z) = q ((Ψ).onH n z) := by
    change u.column.transport n (((SΓ).Y.B.cohom (u.f u.Q) (u.f u.Q) n)
      ((u.src.f.thenMap (u.arrow.endMap u.Q)).onH n z)) = _
    rw [StrictDG.thenMap_H, DG.Strict.endMap_H]
    have hc :
      ((SΓ).Y.B.cohom (u.f u.Q) (u.f u.Q) n)
        (u.arrow.actual.onH u.Q u.Q n (u.src.f.onH n z)) =
      u.F.atDeg u.Q u.Q n ((Perf.perf Dfull).B.cohom u.Q u.Q n (u.src.f.onH n z)) :=
      Subtype.ext (u.arrow.square u.Q u.Q n (u.src.f.onH n z)).symm
    rw [hc]
    exact x.restriction n z
  have hp := h n hn
  constructor
  · intro a b hab
    apply hp.1
    apply q.injective
    exact (he a).symm.trans ((congrArg e hab).trans (he b))
  · intro a
    obtain ⟨z,hz⟩ := hp.2 (q.symm (e a))
    refine ⟨z,e.injective ?_⟩
    exact (he z).trans (by rw [hz,q.apply_symm_apply])

variable {I : Type} [Fintype I] [DecidableEq I]
variable (E : Equation k I R) (m : Morse k)
variable (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
variable (cw : CW93PublishedFiniteStatement31 k R)
variable (st : NativeDepthSingletonExtendStacks090R31 (P k I))

def lower : ActualCanonicalBoothLowerChoices85 (M:=M) E Perf m :=
  actualBoothLowerFromJointSYAndRegular85 SΓ Perf x.u E m hDr cw st
    x.shifts x.descent x.ext

omit [IsNoetherianRing R] [IsDomain R] [Nontrivial ((C R M).A k)] in
theorem nonpositive
    (h : NativeActualLiteralBoothWordNonpositive85 k R M B) :
    (ActualCanonicalBoothLowerChoices85.toSite E Perf m (x.lower E m hDr cw st)).Nonpositive 3 := by
  intro dim depth n hn
  exact x.inducedNonpositive
    (B.transported_nonpositive (Fibre.ofEquiv (F:=E.F) E.coords) cw (h dim depth)) n hn

omit [IsNoetherianRing R] [IsDomain R] [Nontrivial ((C R M).A k)] in
theorem regular :
    ownBoothCanonicalRegularAction85
      (ActualCanonicalBoothLowerChoices85.toSite E Perf m (x.lower E m hDr cw st)) := by
  intro a
  change (x.u.column.transport 0 (x.u.F.atDeg x.u.Q x.u.Q 0
    ((Perf.perf Dfull).B.cohom x.u.Q x.u.Q 0 (x.u.src.f.onH 0 (coefficient ((C R M).data k) a))))).val =
      (SΓ).image.map (ExactImage.regularAction a)
  rw [x.restriction]
  exact actualSYBoothStrictPsi_chosenGammaCoefficient85 k R M Ψ B.transported_onCoeff a

#print axioms NativeActualBoothPerfectExtensionAtLiteralWord85.inducedNonpositive
#print axioms NativeActualBoothPerfectExtensionAtLiteralWord85.nonpositive
#print axioms NativeActualBoothPerfectExtensionAtLiteralWord85.regular
end NativeActualBoothPerfectExtensionAtLiteralWord85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
