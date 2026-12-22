import HigherReconstruction.DiagonalBRTVDrinfeldConeHullReplete31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondPerfectConeLabelInvariant31

/-! Compare the cone denominator in the literal pretr hull with
a genuine represented cone of the same actual Q₁ class, without
replacing the R-perfect labels or granting a localization law. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))

abbrev actualKoszulCohsPerfectHZeroLabel31 (X : Table.OriginalHZeroObj31 Q₁.dg) : Prop :=
  nativeKoszulPerfectProjectiveLabel31 s X.val

include a h₁ in
theorem actualKoszulCohsPerfectHZeroLabel_iso31
    {A B : Table.OriginalHZeroObj31 Q₁.dg} (e : A ≅ B) :
    actualKoszulCohsPerfectHZeroLabel31 s Q₁ A ↔ actualKoszulCohsPerfectHZeroLabel31 s Q₁ B := by
  let E := actualKoszulCohsFirstDrinfeldToREquiv31 s Q₁ a h₁
  exact (actualKoszulCohsSecondDrinfeldPerfectLabel_iff31 s Q₁ a h₁ A.val).trans
    ((firstDerivedPerfect31_iff_of_iso (E.functor.mapIso e)).trans
      (actualKoszulCohsSecondDrinfeldPerfectLabel_iff31 s Q₁ a h₁ B.val).symm)

variable {CH : Type*} [Category CH]
variable (i₁ : Table.OriginalHZeroObj31 Q₁.dg ⥤ CH) [i₁.Full] [i₁.Faithful]
variable (cone : CategoryTheory.Arrow CH → CH)

/-- The named display must identify the actual represented cone Z
with the formal mapping cone of the image of the same class f. -/
def ActualKoszulCohsDrinfeldHullConeDisplays31 : Prop :=
  ∀ {A B Z : actualKoszulFiniteProjectiveObj31 F} (f : Q₁.dg.Hom A B 0),
    Q₁.dg.ConeOverClass31 f Z →
      Nonempty (i₁.obj ⟨Z⟩ ≅ cone (CategoryTheory.Arrow.mk
        (i₁.map (show (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg) ⟶ ⟨B⟩ from f))))

include a h₁ in
theorem actualKoszulCohsSecondHullDenom_iff_perfectCone31
    (display : ActualKoszulCohsDrinfeldHullConeDisplays31 Q₁ i₁ cone)
    {A B Z : actualKoszulFiniteProjectiveObj31 F} (f : Q₁.dg.Hom A B 0)
    (hc : Q₁.dg.ConeOverClass31 f Z) :
    drinfeldHullConeDenom31 i₁ (actualKoszulCohsPerfectHZeroLabel31 s Q₁) cone
      (i₁.map (show (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg) ⟶ ⟨B⟩ from f)) ↔
      nativeKoszulPerfectProjectiveLabel31 s Z := by
  obtain ⟨e⟩ := display f hc
  exact drinfeldHullConeDenom_on_map31 i₁ (actualKoszulCohsPerfectHZeroLabel31 s Q₁)
    (fun {_ _} j => actualKoszulCohsPerfectHZeroLabel_iso31 s Q₁ a h₁ j)
    cone (show (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg) ⟶ ⟨B⟩ from f) e

#print axioms actualKoszulCohsPerfectHZeroLabel_iso31
#print axioms ActualKoszulCohsDrinfeldHullConeDisplays31
#print axioms actualKoszulCohsSecondHullDenom_iff_perfectCone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
