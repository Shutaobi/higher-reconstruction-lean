import HigherReconstruction.DiagonalBRTVActualLiteralCanonicalProjection31
import HigherReconstruction.DiagonalBRTVRouteHZeroObjectMatch31
import HigherReconstruction.DiagonalBRTVOrdCoker
import HigherReconstruction.DiagonalBRTVActualSYReferenceBoundedRealization31

/-! Once the fixed literal MF computation model is equipped with its
actual coherent projection via the inverse of canonical Σ, the
comparison on this chart is literally the identity dg route. Its
Entry mark and the original PV arrow follow, with no condition on
an independently chosen same-label comparison. This does not compare
the resulting dg enhancements for different presentations of R. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
variable (hCokerEquiv : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence)
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
local notation "T" => actualLiteralCanonicalSingularity31 k s a hCokerEquiv
local notation "E" => actualSYLiteralCokerEquiv31 k s a hCokerEquiv
set_option maxRecDepth 4300

def actualLiteralCanonicalOrlov31 : Orlov s (T) (ordinary F) where
  forward _ := Route.identityLeg (ordinary F).model

theorem actualLiteralCanonicalOrlov_entry31 :
    (actualLiteralCanonicalOrlov31 k s a hCokerEquiv).Entry := by
  intro b Q
  change Nonempty ((ordinary F).model.dg.Match ((T).coh.atModule (s.entryCok Q)) (ULift.up Q))
  let e := actualLiteralCanonicalProjection_CokUnit31 k s a hCokerEquiv (ULift.up Q)
  exact ⟨Table.match_of_originalHZeroIso31 (ordinary F).model.dg e.symm⟩

theorem actualLiteralCanonicalOrlov_coker31 :
    (actualLiteralCanonicalOrlov31 k s a hCokerEquiv).Coker :=
  (actualLiteralCanonicalOrlov31 k s a hCokerEquiv).by_entry (actualLiteralCanonicalOrlov_entry31 k s a hCokerEquiv)

variable [IsLocalRing R]
theorem actualLiteralCanonicalKoszul31 : Koszul s (T) := by
  intro p hn h b hb
  let A := s.cokernel (PointRecovery.point hb)
  let B := Coh.residue R
  let f : A.M →ₗ[R] B.M := s.comparison h hb
  let u : (⟨(S).coh.atModule A⟩ : Table.OriginalHZeroObj31 (S).model.dg) ⟶ ⟨(S).coh.atModule B⟩ :=
    (S).coh.fromMap (M:=A) (N:=B) f
  let G := (E).inverse
  letI : IsIso u := (Table.originalHZero_isIso_iff31 (S).model.dg _).mpr
    (actualSYReferenceKoszul31 k s p hn h b hb)
  change (T).model.dg.Invertible ((T).coh.fromMap (M:=A) (N:=B) f)
  rw [actualLiteralCanonicalProjection_read31 k s a hCokerEquiv]
  exact (Table.originalHZero_isIso_iff31 (T).model.dg _).mp (inferInstanceAs (IsIso (G.map u)))

theorem actualLiteralFixedEntryAndPV31 :
    ∃ O : Orlov s (T) (ordinary F), O.Entry ∧ Koszul s (T) :=
  ⟨actualLiteralCanonicalOrlov31 k s a hCokerEquiv, actualLiteralCanonicalOrlov_entry31 k s a hCokerEquiv,
    actualLiteralCanonicalKoszul31 k s a hCokerEquiv⟩

#print axioms actualLiteralCanonicalOrlov31
#print axioms actualLiteralCanonicalOrlov_entry31
#print axioms actualLiteralCanonicalOrlov_coker31
#print axioms actualLiteralCanonicalKoszul31
#print axioms actualLiteralFixedEntryAndPV31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
