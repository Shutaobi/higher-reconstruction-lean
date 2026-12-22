import HigherReconstruction.DiagonalBRTVActualSYReferenceSingularity31
import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaDoubleLocalization31
import HigherReconstruction.DiagonalBRTVCWActualCW73FirstDerived31
import HigherReconstruction.DiagonalBRTVOriginalPVFromNativeBoundedRealization31

/-! The reference full SY model genuinely satisfies the native bounded
quotient realization interface. Both inversions use actual Θ and the
proved native CW73 witness; the entire coherent ordinary square is
definitionally the same projection. This is deliberately not an
identification with another selected, marked S. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh CWArityRows31
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

def actualSYHZeroToReference31 :
    ActualSYHZeroObj31 k R ⥤ OriginalTableHZero31 (actualSYReferenceModel31 k (R:=R)) where
  obj A := ⟨A.native⟩
  map f := f
  map_id _ := rfl
  map_comp f g := (actualSYTableHZero_comp31 k f g).symm

def actualSYReferenceFromBounded31 :
    BoundedCoh R ⥤ OriginalTableHZero31 (actualSYReferenceModel31 k (R:=R)) :=
  nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToReference31 k

theorem actualSYReferenceFromBounded_perfect31 :
    (perfectCone31 R).IsInvertedBy (actualSYReferenceFromBounded31 k) := by
  intro A B f hf
  let G := nativeThetaHZeroFunctor31 k (R:=R)
  letI : IsIso (G.map f) :=
    nativeThetaHZero_inverts_perfect31 k (actualCW73FirstDerivedHomInvariant31 k (R:=R)) f hf
  exact inferInstanceAs (IsIso ((actualSYHZeroToReference31 k).map (G.map f)))

theorem actualSYReferenceFromBounded_quasi31 :
    (quasiIso R).IsInvertedBy (actualSYReferenceFromBounded31 k) := by
  intro A B f hf
  exact actualSYReferenceFromBounded_perfect31 k f (quasiIso_le_perfectCone31 R f hf)

theorem actualSYReferenceFromBounded_ordinary31 :
    OriginalCohCat31.stalkFunctor31 R ⋙ actualSYReferenceFromBounded31 k =
      OriginalCohCat31.projectionFunctor31 (actualSYReferenceSingularity31 k) := rfl

def actualSYReferenceBoundedRealization31 :
    OriginalNativeBoundedRealization31 (actualSYReferenceSingularity31 k (R:=R)) where
  fromBounded := actualSYReferenceFromBounded31 k
  quasi := actualSYReferenceFromBounded_quasi31 k
  perfectCone := actualSYReferenceFromBounded_perfect31 k
  ordinary := eqToIso (actualSYReferenceFromBounded_ordinary31 k)

theorem actualSYReferenceKoszul31 {I : Type u} [Fintype I] [IsLocalRing R] {w : P k I}
    (s : Fibre k R w) : Koszul s (actualSYReferenceSingularity31 k) :=
  originalKoszul_of_bounded_quotientRealization31 s _ (actualSYReferenceBoundedRealization31 k)

#print axioms actualSYReferenceFromBounded31
#print axioms actualSYReferenceFromBounded_perfect31
#print axioms actualSYReferenceFromBounded_quasi31
#print axioms actualSYReferenceFromBounded_ordinary31
#print axioms actualSYReferenceBoundedRealization31
#print axioms actualSYReferenceKoszul31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
