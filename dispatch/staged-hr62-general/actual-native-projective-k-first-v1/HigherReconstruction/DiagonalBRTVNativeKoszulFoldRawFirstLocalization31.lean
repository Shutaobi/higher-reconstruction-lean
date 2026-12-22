import HigherReconstruction.DiagonalBRTVNativeKoszulProjectiveStage31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldRawInvertsQuasi31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Actual bounded projective K Fold and cokernel into the original
chosen S.H⁰ after the first localization.  No claim about arbitrary K
representatives, K-perfect quotient, or an all-degree comparison. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian PointRecovery.Morita KoszulBounded31 CategoryTheory
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
open PointRecovery.Morita.Table (OriginalHZeroObj31 originalHZero_isIso_iff31)
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
set_option maxRecDepth 4800

def foldOriginalHZeroFunctor31 :
    ProjectiveStage31 A.normalized.potential ⥤ OriginalHZeroObj31 U.singular.model.dg where
  obj X := ⟨foldOriginalMark31 U X.base X.projective⟩
  map {X Y} f := foldOriginalHZero31 U X.projective Y.projective (f : X.base ⟶ Y.base)
  map_id X := foldOriginalHZero_one31 U nz X.projective
  map_comp {X Y V} f g := foldOriginalHZero_comp31 U nz X.projective Y.projective V.projective
    (f : X.base ⟶ Y.base) (g : Y.base ⟶ V.base)

theorem foldOriginalHZeroFunctor_inv31 :
    (ProjectiveStage31.quasi31 A.normalized.potential).IsInvertedBy (foldOriginalHZeroFunctor31 U nz) := by
  intro X Y f hf
  change IsIso (show (⟨foldOriginalMark31 U X.base X.projective⟩ :
    OriginalHZeroObj31 U.singular.model.dg) ⟶ ⟨foldOriginalMark31 U Y.base Y.projective⟩ from
      foldOriginalHZero31 U X.projective Y.projective (f : X.base ⟶ Y.base))
  exact (originalHZero_isIso_iff31 U.singular.model.dg _).mpr
    ⟨foldOriginalHZeroInverse31 U X.projective Y.projective (f : X.base ⟶ Y.base) hf,
      foldOriginalHZeroInverse_source31 U nz X.projective Y.projective (f : X.base ⟶ Y.base) hf,
      foldOriginalHZeroInverse_target31 U nz X.projective Y.projective (f : X.base ⟶ Y.base) hf⟩

def foldOriginalFirst31 :
    ProjectiveStage31.first31 A.normalized.potential ⥤ OriginalHZeroObj31 U.singular.model.dg :=
  Localization.Construction.lift (foldOriginalHZeroFunctor31 U nz) (foldOriginalHZeroFunctor_inv31 U nz)

theorem foldOriginalFirst_fac31 :
    ProjectiveStage31.q31 A.normalized.potential ⋙ foldOriginalFirst31 U nz =
      foldOriginalHZeroFunctor31 U nz :=
  Localization.Construction.fac _ (foldOriginalHZeroFunctor_inv31 U nz)

#print axioms foldOriginalHZeroFunctor31
#print axioms foldOriginalHZeroFunctor_inv31
#print axioms foldOriginalFirst31
#print axioms foldOriginalFirst_fac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
