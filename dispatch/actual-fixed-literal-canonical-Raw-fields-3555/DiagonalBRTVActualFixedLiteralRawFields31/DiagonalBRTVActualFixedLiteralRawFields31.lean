import HigherReconstruction.DiagonalBRTVActualLiteralFixedEntryPV31
import HigherReconstruction.DiagonalBRTVRaw

/-! Separate the literal mark data over one typed fibre from the
normalized chart's Raw constructor. The fields retain the exact
old Presentation and cone convention of the given Z and K. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
universe u v
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L]
set_option maxRecDepth 4300

structure FixedLiteralMarkedFields31 (Z : Cat.DG k L) (K : O) where
  singular : Singularity k R
  original : Presentation singular Z K
  orlov : Orlov s singular (ordinary F)
  coker : orlov.Entry
  pv : Koszul s singular
  cones : Z.ConeConvention

section Literal
variable (k) (a : Affine F)
variable (hCokerEquiv : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence)
variable {Z : Cat.DG k L} {K : O}

def fixedLiteralMarkedFields31
    (original : Presentation (actualLiteralCanonicalSingularity31 k s a hCokerEquiv) Z K)
    (cones : Z.ConeConvention) : FixedLiteralMarkedFields31 s Z K where
  singular := actualLiteralCanonicalSingularity31 k s a hCokerEquiv
  original := original
  orlov := actualLiteralCanonicalOrlov31 k s a hCokerEquiv
  coker := actualLiteralCanonicalOrlov_entry31 k s a hCokerEquiv
  pv := actualLiteralCanonicalKoszul31 k s a hCokerEquiv
  cones := cones

end Literal

section Source
variable [CharZero k] [DecidableEq I] {J : Type v} [Fintype J]
variable {Z : Cat.DG k L} {K : O} (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)

def fixedLiteralMarkedFields_toOriginalRaw31
    (M : FixedLiteralMarkedFields31 (Source.presentation A e) Z K) : Source.Raw A e Z K :=
  ⟨M.singular,M.original,M.orlov,M.coker,M.pv,M.cones⟩

end Source

#print axioms fixedLiteralMarkedFields31
#print axioms fixedLiteralMarkedFields_toOriginalRaw31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
