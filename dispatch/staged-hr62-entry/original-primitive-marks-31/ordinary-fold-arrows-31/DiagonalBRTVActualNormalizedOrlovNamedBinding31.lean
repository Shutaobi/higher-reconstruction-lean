import HigherReconstruction.DiagonalBRTVActualNormalizedOrlovProvenance31
import HigherReconstruction.DiagonalBRTVOriginalPublishedOrlovForward31

/-! Precise same-fixture binding of BRTV Theorem 2.49 and the
Efimov–Positselski Theorem 2.7 cokernel-on-morphisms statement.
The literature conclusion is for genuine canonical ψ. Its identification
with the actual innermost Normalization.comparison is a separate field,
not inferred from object-only cokernel data. -/
noncomputable section

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open CategoryTheory
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV
open BRTV.Source.Raw
open Periodic
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [DecidableEq I] [Fintype I] [CharZero k] [IsLocalRing R]
  {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (m : Morse k) (t : p.Normalization m)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

/-- For the same objects, base map and literal matrix table, this is
the precise residual data: the published ψ with its literal coker
on-map normalization, and the compatibility of the existing fixture's
forward H⁰ functor with it. No new S, field or fibre occurs. -/
structure NormalizedOrlovNamedBinding31 where
  ψ : Route p.singular.model (ordinary (E.split m).normalized.potential).model
  coker : PublishedEntryCokerReadback31 (p.normalized m t) ψ.originalHZeroEquiv31
  forward :
    ((t.comparison.forward (BRTV.Source.regular_fibre (E.split m) (E.split_nz m))).originalHZeroEquiv31).functor ≅
      ψ.originalHZeroEquiv31.functor

/-- A genuine dg-route identification suffices, without equality of
two choices of inverse functor. This equality is not supplied by t.coker. -/
def normalizedOrlovNamedBinding_of_dg_eq31
    (ψ : Route p.singular.model (ordinary (E.split m).normalized.potential).model)
    (c : PublishedEntryCokerReadback31 (p.normalized m t) ψ.originalHZeroEquiv31)
    (h : t.comparison.forward (BRTV.Source.regular_fibre (E.split m) (E.split_nz m)) = ψ) :
    NormalizedOrlovNamedBinding31 p m t where
  ψ := ψ
  coker := c
  forward := eqToIso (congrArg (fun r => r.originalHZeroEquiv31.functor) h)

def normalizedOrlovEntryNorm_of_binding31 (N : NormalizedOrlovNamedBinding31 p m t) :
    OriginalOrlovEntryNormalization31 (p.normalized m t) (E.split_nz m) :=
  originalOrlovEntryNorm_of_published_forward31 (p.normalized m t) (E.split_nz m)
    N.ψ.originalHZeroEquiv31 N.forward N.coker

#print axioms normalizedOrlovNamedBinding_of_dg_eq31
#print axioms normalizedOrlovEntryNorm_of_binding31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Original
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar
open BRTV.Source.Raw
open Periodic
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (a : Original E M K m)

def marked_orlov_entryNorm_of_named_binding31
    (N : Models.NormalizedOrlovNamedBinding31 a.original m a.normalization) :
    OriginalOrlovEntryNormalization31 a.common.marked (E.split_nz m) :=
  Models.normalizedOrlovEntryNorm_of_binding31 a.original m a.normalization N

#print axioms marked_orlov_entryNorm_of_named_binding31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Original
end
