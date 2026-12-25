import HigherReconstruction.PaperJoins.Sec085NativeActualBoothPerfectExtensionAtLiteralWord
import HigherReconstruction.PaperJoins.Sec053OriginalFreeColumnBoothSiteGivesWholeDsg
import HigherReconstruction.PaperJoins.Sec053OriginalMCMSummandFromActualBooth646Input

/-! Generic original NCCR use of the canonical native SY and literal
derived-quotient action constructed for §8. This is for any original
hypersurface equation E, with no D5-specific geometry or classification
premise. The only right-hand choice is the extension of the actual same
ψ and its all-degree restriction to the actual free column. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic PointRecovery.Morita
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000

variable {k R M : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]

/-- The genuine Keller extension of the native ψ and the exact named
nonpositive Booth comparison on the same action. Independent of the
equation's normalized model and any given phi. Not a choice of a site. -/
structure NativeOriginalBoothLiteralRight53
    (A : Order k R M) (Perf : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k) where
  data : letI := A.active; ActualNativeBoothLiteralRightInput85 k R M Perf

variable {A : Order k R M} {Perf : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k}
  (x : NativeOriginalBoothLiteralRight53 A Perf)
variable {I : Type} [Fintype I] [DecidableEq I]
variable (E : Equation k I R) (m : Morse k)
variable (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
variable (cw : CW93PublishedFiniteStatement31 k R)
variable (st : NativeDepthSingletonExtendStacks090R31 (P k I))

def NativeOriginalBoothLiteralRight53.site : BoothSite E M Perf m := by
  letI := A.active
  exact ActualCanonicalBoothLowerChoices85.toSite E Perf m
    (x.data.extension.lower E m hDr cw st)

/-- No arbitrary comparison is supplied on the constructed site. Restriction
to the actual ψ and its named nonpositive theorem give the comparison. -/
theorem NativeOriginalBoothLiteralRight53.siteNonpositive :
    (x.site E m hDr cw st).Nonpositive 3 := by
  letI := A.active
  exact x.data.extension.nonpositive E m hDr cw st x.data.psiNonpositive

/-- Explicit optional read of the ordinary left action on the free column,
which is not required as an additional premise of the ring consumer. -/
theorem NativeOriginalBoothLiteralRight53.siteRegular :
    ownBoothCanonicalRegularAction85 (x.site E m hDr cw st) := by
  letI := A.active
  exact x.data.extension.regular E m hDr cw st

/-- Actual NCCR generator consequence on the very same constructed site.
The original summand M generates all of its singularity category, rather
than a separately asserted residue-object equivalence. -/
theorem NativeOriginalBoothLiteralRight53.whole :
    Nonempty (_root_.HigherReconstruction.Periodic.Cat.Path
      (Perf.model (full ((C R M).data k))).Z (x.site E m hDr cw st).sg) :=
  originalFreeColumnBoothSiteGivesWholeDsg53 A (x.site E m hDr cw st)
    (originalBooth646OnOriginalMCM53 A (x.site E m hDr cw st)
      (x.siteNonpositive E m hDr cw st))

#print axioms NativeOriginalBoothLiteralRight53.site
#print axioms NativeOriginalBoothLiteralRight53.siteNonpositive
#print axioms NativeOriginalBoothLiteralRight53.siteRegular
#print axioms NativeOriginalBoothLiteralRight53.whole
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
