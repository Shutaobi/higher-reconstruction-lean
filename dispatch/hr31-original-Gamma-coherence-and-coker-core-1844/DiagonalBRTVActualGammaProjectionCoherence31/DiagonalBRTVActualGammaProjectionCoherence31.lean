import HigherReconstruction.DiagonalBRTVExactGammaHZeroFunctor31
import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31
import HigherReconstruction.KJBase

/-! The two original ordinary projection functors at a fixed Models
fixture. The actual `module` field gives an endpoint match for each
coherent module, but no naturality between the actual Gamma map and
the already supplied S.coh.fromMap. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open CategoryTheory
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [DecidableEq I] [Fintype I]
  {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ)
  (J : ExactImage R Y.G Γ)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

/-- Use the existing includeΓ and the original supplied ExactImage,
not a replacement coherent embedding. -/
def originalGammaInSing31 :
    OriginalCohCat31 R ⥤ Table.OriginalHZeroObj31 p.singular.model.dg :=
  J.originalGammaHZeroFunctor31 ⋙ p.includeΓ.originalHZeroFunctor31

def originalSProjection31 : OriginalCohCat31 R ⥤ Table.OriginalHZeroObj31 p.singular.model.dg where
  obj M := ⟨p.singular.coh.atModule M.coh⟩
  map {M N} f := p.singular.coh.fromMap (M:=M.coh) (N:=N.coh) f
  map_id M := p.singular.coh.one M.coh
  map_comp {M N T} f g := p.singular.coh.mul (M:=M.coh) (N:=N.coh) (T:=T.coh) f g

/-- What the existing Models.module really proves: individual endpoint
isomorphisms, not a natural isomorphism. -/
omit [DecidableEq I] in
theorem originalGammaProjection_object31 (M : OriginalCohCat31 R) :
    Nonempty ((p.originalGammaInSing31 J).obj M ≅ (p.originalSProjection31).obj M) := by
  obtain ⟨m⟩ := p.module M.coh
  exact ⟨Table.originalHZeroMatchIso31 p.singular.model.dg m⟩

/-- Minimal additional same-fixture compatibility on ordinary arrows:
one coherent family is used for all f. No claim is made for an
arbitrary choice of the existing p.module witnesses. -/
structure OriginalGammaProjectionCoherence31 where
  η (M : OriginalCohCat31 R) : (p.originalGammaInSing31 J).obj M ≅ (p.originalSProjection31).obj M
  square {M N : OriginalCohCat31 R} (f : M ⟶ N) :
    (p.originalGammaInSing31 J).map f ≫ (η N).hom =
      (η M).hom ≫ p.singular.coh.fromMap (M:=M.coh) (N:=N.coh) f

def originalGammaProjection_natIso31 (C : OriginalGammaProjectionCoherence31 p J) :
    p.originalGammaInSing31 J ≅ p.originalSProjection31 :=
  NatIso.ofComponents C.η (fun f => C.square f)

#print axioms originalGammaInSing31
#print axioms originalSProjection31
#print axioms originalGammaProjection_object31
#print axioms originalGammaProjection_natIso31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
