import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedFunctor31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedWholeResidueIso31

/-! The projection and Σ use two genuinely different *wrappers* of
the same underlying H⁰ table. Rewrap labels and keep every arrow,
identity and composite literally unchanged. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory PointRecovery PointRecovery.Morita
open SYStalk.OmegaCup31
universe u

def originalTableHZeroAsTable31 {k : Type u} [Field k]
    (M : Morita.Category.{u,u,u+1} k) :
    OriginalTableHZero31 M ⥤ Table.OriginalHZeroObj31 M.dg where
  obj X := ⟨X.obj⟩
  map x := x
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev canonicalSigmaPrintedProjection31 (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    OriginalCohCat31 R ⥤ canonicalSigmaPrintedHZeroTarget31 k R :=
  (canonicalPrintedRefQ31 k R) ⋙
    originalTableHZeroAsTable31 (canonicalSigmaPrintedReference31 k R).model

#print axioms originalTableHZeroAsTable31
#print axioms canonicalSigmaPrintedProjection31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
