import HigherReconstruction.PaperJoins.Sec085CanonicalBoothSiteFromLowerChoices
import HigherReconstruction.PaperJoins.Sec085BoothCanonicalSYOriginalAndNormalizedFromGamma

/- Raw model dictionary for Booth 6.2.4–6.3.1.  No input supplies
   two independently chosen BRTV models, normalization, a Keller
   comparison, a marked MF path, a stable H⁰ result, or Corollary 8.5.
   Use only on a genuine singularity enhancement of this R and the
   genuine perfect right-module model containing the regular module. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Periodic.Cat Periodic.Cat.DG
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic PointRecovery.Morita
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]

/-- This is a model over R alone, independently of c,d, the quartet
   of comparisons and the specific free generator.  In applications
   the module comparison is the natural identification of stalk
   finite modules, not merely an arbitrary object permutation. -/
structure ActualFiniteModuleSYRealization85 (k R : Type) [Field k] [CommRing R]
    [Algebra k R] [IsLocalRing R] where
  Y : Cat.World.{0,1} k
  Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O
  image : ExactImage R Y.G Γ
  inc : Y.enhancement.dg.Embedding (actualSYReferenceSingularity31 k (R:=R)).model.dg
  agree : ∀ N : BRTV.Coh R, Nonempty
    ((actualSYReferenceSingularity31 k (R:=R)).model.dg.Match (inc.obj (Γ N.M))
      ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule N))
  cones : Y.B.ConeConvention
  fill : Y.G.Fill

variable (S : ActualFiniteModuleSYRealization85 k R)
variable (K : Cat.Perfect.{0,1} k)

/-- The actual lift of Σ of Booth 6.3.1 with the regular right Q,
   its canonical End(Q) edge and its specified fibre Λe.  It does not
   assert that Σ is a quasi-equivalence, or any property of the
   coker, A∞ orbit, or coefficient action. -/
structure ActualRegularBoothFunctorAtQuotient85
    (S : ActualFiniteModuleSYRealization85 k R) (K : Cat.Perfect.{0,1} k)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module k M] [IsScalarTower k R M] where
  f : (K.perf (full ((C R M).data k))).O → S.Y.O
  F : Cat.Functor (K.perf (full ((C R M).data k))).G S.Y.G f
  Q : (K.perf (full ((C R M).data k))).O
  gen : (K.perf (full ((C R M).data k))).G.Generator Q
  arrow : Strict (K.perf (full ((C R M).data k))).B S.Y.B F
  src : Edge (full ((C R M).data k)) ((K.perf (full ((C R M).data k))).B.endDG Q)
  column : S.Y.G.Iso (f Q)
    (@S.Γ (FreeComponent.Column R M) _ _ (ExactImage.finiteColumn R M)) 0

variable (u : ActualRegularBoothFunctorAtQuotient85 S K M)

/-- Drinfeld descent and split-completion on the literally selected
   target thick(Σ Q); this is not u's conclusion and the target is
   not another arbitrary perfect world. -/
def actualBoothLowerFromJointSYAndRegular85
    (E : Equation k I R) (m : Morse k)
    (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cw : CW93PublishedFiniteStatement31 k R)
    (st : NativeDepthSingletonExtendStacks090R31 (P k I))
    (shifts : (K.perf (full ((C R M).data k))).G.Shifts)
    (descent : Descends (K.perf (full ((C R M).data k))).B
      (K.model (full ((C R M).data k))).W (K.model (full ((C R M).data k))).q
      (K.perf (full ((C R M).data k))).G.Intrinsic (S.Y.B.full (S.Y.G.thickOf (u.f u.Q))))
    (ext : ExtendsTo (K.model (full ((C R M).data k))).W
      (K.model (full ((C R M).data k))).Z.B (K.model (full ((C R M).data k))).ι
      (S.Y.B.full (S.Y.G.thickOf (u.f u.Q)))) :
    ActualCanonicalBoothLowerChoices85 (M:=M) E K m where
  sg := S.Y
  Γ := S.Γ
  image := S.image
  original := OneCurve.Four.Models.actualBoothCanonicalSYOriginalModels85
    E S.Y S.Γ S.inc S.agree hDr cw st
  normalization := OneCurve.Four.Models.actualBoothCanonicalSYOriginalNormalization85
    E S.Y S.Γ S.inc S.agree hDr cw st m S.cones
  f := u.f
  F := u.F
  Q := u.Q
  gen := u.gen
  arrow := u.arrow
  src := u.src
  column := u.column
  shifts := shifts
  fill := S.fill
  descent := descent
  ext := ext

#print axioms actualBoothLowerFromJointSYAndRegular85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
