import HigherReconstruction.PaperJoins.Sec078OriginalBoothWorldCanonicalWholeRoute
import HigherReconstruction.PaperJoins.Sec042ActualNormalizedChartToCanonicalSupported
import HigherReconstruction.PaperJoins.Sec021ActualSYReferencePVNormalizedFullSource

/- Use the actual canonical SY category of R once, for both the
original hypersurface and its formal splitting. The chosen γ is
identified with the actual stalks on that same category, not with
arbitrary replacement objects in a second singularity model. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open CategoryTheory PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic ResidueDual.Node.Chart Periodic
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 2600000

variable {k I R : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [CommRing R] [Algebra k R] [IsLocalRing R]
  (E : Equation k I R) (Y : Cat.World.{0,1} k)
  (Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O)
  (inc : Y.enhancement.dg.Embedding (actualSYReferenceSingularity31 k (R:=R)).model.dg)
  (agree : ∀ N : BRTV.Coh R, Nonempty
    ((actualSYReferenceSingularity31 k (R:=R)).model.dg.Match (inc.obj (Γ N.M))
      ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule N)))
  (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
  (cw : CW93PublishedFiniteStatement31 k R)
  (st : NativeDepthSingletonExtendStacks090R31 (P k I))

def actualBoothCanonicalSYOriginalModels85 : Models E Y Γ := by
  let s := BRTV.Fibre.ofEquiv (F:=E.F) E.coords
  letI : IsNoetherianRing R := s.noetherian
  let u := constructedProjectiveQuartetInputsOfStacks090R31 s
    (BRTV.affine E.nz) (Fintype.card I - 1)
    (nonzeroEquationCardPred31 E.sing E.nz) hDr
    (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R) cw st
  exact { singular := actualSYReferenceSingularity31 k (R:=R)
          matrix := BRTV.ordinary E.F
          includeΓ := inc
          module := agree
          orlov := u.orlov31 (BRTV.affine E.nz)
          coker := (u.orlov31 (BRTV.affine E.nz)).by_entry (u.entry31 (BRTV.affine E.nz)) }

def actualBoothCanonicalSYOriginalNormalization85 (m : Morse k)
    (cones : Y.B.ConeConvention) :
    (actualBoothCanonicalSYOriginalModels85 E Y Γ inc agree hDr cw st).Normalization m := by
  let A := E.split m
  have nz : A.potential ≠ 0 := E.split_nz m
  let s := BRTV.Source.presentation A (E.chart m)
  letI : IsNoetherianRing R := (BRTV.Fibre.ofEquiv (F:=E.F) E.coords).noetherian
  let u : BRTV.Fibre.ConstructedProjectiveQuartetInputs31 s :=
    constructedProjectiveQuartetInputsOfStacks090R31 s
      (BRTV.Source.regular_fibre A nz) (Fintype.card I - 1)
      (BRTV.Source.normalizedEquationCardPred31 A nz) hDr
      (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R) cw st
  exact { comparison := u.orlov31 (BRTV.Source.regular_fibre A nz)
          coker := u.entry31 (BRTV.Source.regular_fibre A nz)
          pv := actualSYReferenceAllOriginalKoszul21 k s
          cones := cones }

#print axioms actualBoothCanonicalSYOriginalModels85
#print axioms actualBoothCanonicalSYOriginalNormalization85
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
