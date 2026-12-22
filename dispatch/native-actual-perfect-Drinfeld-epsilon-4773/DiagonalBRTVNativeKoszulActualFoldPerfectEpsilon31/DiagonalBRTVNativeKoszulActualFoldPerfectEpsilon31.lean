import HigherReconstruction.DiagonalBRTVNativeRActualFoldPerfectObjects31
import HigherReconstruction.DiagonalBRTVNativeFoldProjectiveLiftConeZero31
import HigherReconstruction.DiagonalBRTVOriginalHZeroIdentityZeroBoundary31

/-! Choose the true degree -1 contraction of the literal Fold of
every strict projective K label lying in the image, up to actual q₁
iso, of the original derived R-perfect subcategory. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

def nativeKoszulPerfectProjectiveLabel31 (A : actualKoszulFiniteProjectiveObj31 F) : Prop :=
  ∃ X : FirstDerived R, FirstDerivedPerfect31 X ∧
    Nonempty ((nativeKoszulDerived31 s).obj X ≅ (q31 F).obj A.val)

variable [Fintype I]

private abbrev nativePerfectEpsilonLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => nativePerfectEpsilonLiteralTable31 F

theorem nativeKoszulActualFoldPerfect_identZero31 (a : Affine F)
    (A : actualKoszulFiniteProjectiveObj31 F) (h : nativeKoszulPerfectProjectiveLabel31 s A) :
    (ℒ).ident (actualCohsFoldLabel31 A) = 0 := by
  obtain ⟨X,hX,⟨e⟩⟩ := h
  let G := actualKoszulCohsDerivedFoldOnK31 a
  let Y := (nativeKoszulDerived31 s).obj X
  have hY : (ℒ).ident (G.obj Y).val = 0 := nativeRActualDerivedFold_perfect_identZero31 s a hX
  exact nativeFoldStrictLabel_identZero_of_imageIso31 G (actualKoszulCohsDerivedFoldOnK_strict31 a) A Y e.symm hY

theorem nativeKoszulActualFoldPerfect_epsilonExists31 (a : Affine F)
    (A : actualKoszulFiniteProjectiveObj31 F) (h : nativeKoszulPerfectProjectiveLabel31 s A) :
    ∃ ε : ((ℒ).hom (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).X (-1),
      ((ℒ).hom (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).d (-1) ε =
        (ℒ).id (actualCohsFoldLabel31 A) :=
  Table.originalHZero_literal_identZero_boundary31 (ℒ) (actualCohsFoldLabel31 A)
    (nativeKoszulActualFoldPerfect_identZero31 s a A h)

def nativeKoszulActualFoldPerfectEpsilon31 (a : Affine F)
    (A : actualKoszulFiniteProjectiveObj31 F) (h : nativeKoszulPerfectProjectiveLabel31 s A) :
    ((ℒ).hom (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).X (-1) :=
  Classical.choose (nativeKoszulActualFoldPerfect_epsilonExists31 s a A h)

theorem nativeKoszulActualFoldPerfectEpsilon_d31 (a : Affine F)
    (A : actualKoszulFiniteProjectiveObj31 F) (h : nativeKoszulPerfectProjectiveLabel31 s A) :
    ((ℒ).hom (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).d (-1)
      (nativeKoszulActualFoldPerfectEpsilon31 s a A h) = (ℒ).id (actualCohsFoldLabel31 A) :=
  Classical.choose_spec (nativeKoszulActualFoldPerfect_epsilonExists31 s a A h)

#print axioms nativeKoszulActualFoldPerfect_identZero31
#print axioms nativeKoszulActualFoldPerfect_epsilonExists31
#print axioms nativeKoszulActualFoldPerfectEpsilon_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
