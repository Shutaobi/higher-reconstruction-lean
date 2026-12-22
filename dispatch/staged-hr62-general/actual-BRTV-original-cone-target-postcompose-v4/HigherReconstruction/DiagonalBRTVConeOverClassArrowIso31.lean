import HigherReconstruction.DiagonalBRTVConeOverClassPostcomposeIso31
import HigherReconstruction.DiagonalBRTVConeOverClassPrecomposeIso31
import Mathlib.CategoryTheory.Comma.Arrow

/-! A represented original cone is invariant under the same two-sided
ordinary arrow isomorphism. The source and target changes are the two
verified mapping-cone comparisons, not an abstract cone axiom. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}

theorem coneOverClass_of_arrowIso31
    {A B C D Z : S} {f : (⟨A⟩ : OriginalHZeroObj31 L) ⟶ ⟨B⟩}
    {g : (⟨C⟩ : OriginalHZeroObj31 L) ⟶ ⟨D⟩}
    (e : _root_.CategoryTheory.Arrow.mk f ≅ _root_.CategoryTheory.Arrow.mk g) (hf : L.ConeOverClass31 (X:=A) (Y:=B) f Z) :
    L.ConeOverClass31 (X:=C) (Y:=D) g Z := by
  let i : (⟨C⟩ : OriginalHZeroObj31 L) ≅ ⟨A⟩ := (_root_.CategoryTheory.Arrow.leftFunc.mapIso e).symm
  let j : (⟨B⟩ : OriginalHZeroObj31 L) ≅ ⟨D⟩ := _root_.CategoryTheory.Arrow.rightFunc.mapIso e
  have hi : L.Invertible (x:=C) (y:=A) i.hom :=
    (originalHZero_isIso_iff31 L (A:=C) (B:=A) i.hom).mp i.isIso_hom
  have hj : L.Invertible (x:=B) (y:=D) j.hom :=
    (originalHZero_isIso_iff31 L (A:=B) (B:=D) j.hom).mp j.isIso_hom
  have h := coneOverClass_postcompose_invertible31 _ j.hom
    (coneOverClass_precompose_invertible31 f i.hom hf hi) hj
  have e' : g = (i.hom ≫ f) ≫ j.hom :=
    (_root_.CategoryTheory.Arrow.iso_w' e).trans (CategoryTheory.Category.assoc i.hom f j.hom).symm
  exact e'.symm ▸ h

#print axioms coneOverClass_of_arrowIso31
end HigherReconstruction.PointRecovery.Morita.Table
end
