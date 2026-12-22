import HigherReconstruction.DiagonalBRTVRouteHZeroObjectMatch31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31
import HigherReconstruction.DiagonalBRTVOrdCoker

/-! The named BRTV route can now be taken on the *canonical* bounded
and perfect quotient model, not on an arbitrary old chosen fixture.
The exact comparison to be supplied is the selected dg enhancement
whose H⁰-inverse is the already constructed literal cokernel Σ. The
object-level Entry family, including all the actual labels and the
same coherent quotient, then follows internally. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [DecidableEq I]
  [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} (s : Fibre k R F)
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
set_option maxRecDepth 4300

/-- Residual named comparison (BRTV Thm. 2.49 and EP Thm. 2.7),
expressed on the exact canonical SY and literal unfolded MF endpoints.
A mathematical citation is not itself a Lean witness for this
specific dg-model transport. No old Projection occurs in the type. -/
def ActualSYNamedBRTVCanonicalRoute31 : Prop :=
  ∀ (a : Affine F), ∃ r : Route (S).model (ordinary F).model,
    Nonempty (r.originalHZeroEquiv31.inverse ≅ actualSYReferenceLiteralCokerFunctor31 k s a)

def actualSYOrlovOfNamedBRTV31 (c : ActualSYNamedBRTVCanonicalRoute31 k s) :
    Orlov s (S) (ordinary F) where
  forward a := Classical.choose (c a)

omit [DecidableEq I] [IsLocalRing R] in
theorem actualSYOrlovOfNamedBRTV_entry31 (c : ActualSYNamedBRTVCanonicalRoute31 k s) :
    (actualSYOrlovOfNamedBRTV31 k s c).Entry := by
  intro a Q
  let r := (actualSYOrlovOfNamedBRTV31 k s c).forward a
  let e : r.originalHZeroEquiv31.inverse ≅ actualSYReferenceLiteralCokerFunctor31 k s a :=
    (Classical.choose_spec (c a)).some
  change r.symm.carries (ULift.up Q) ((S).coh.atModule (s.entryCok Q))
  apply (r.symm.carries_iff_originalHZeroObjIso31 (ULift.up Q) ((S).coh.atModule (s.entryCok Q))).mpr
  exact ⟨e.app ⟨ULift.up Q⟩⟩

omit [DecidableEq I] [IsLocalRing R] in
theorem actualSYOrlovOfNamedBRTV_coker31 (c : ActualSYNamedBRTVCanonicalRoute31 k s) :
    (actualSYOrlovOfNamedBRTV31 k s c).Coker :=
  (actualSYOrlovOfNamedBRTV31 k s c).by_entry (actualSYOrlovOfNamedBRTV_entry31 k s c)

omit [DecidableEq I] in
theorem actualSYBRTVEntryAndPV_on_fibre31 (c : ActualSYNamedBRTVCanonicalRoute31 k s) :
    ∃ O : Orlov s (S) (ordinary F), O.Entry ∧ Koszul s (S) :=
  ⟨actualSYOrlovOfNamedBRTV31 k s c, actualSYOrlovOfNamedBRTV_entry31 k s c,
    actualSYReferenceKoszul31 k s⟩

#print axioms actualSYOrlovOfNamedBRTV31
#print axioms actualSYOrlovOfNamedBRTV_entry31
#print axioms actualSYOrlovOfNamedBRTV_coker31
#print axioms actualSYBRTVEntryAndPV_on_fibre31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
