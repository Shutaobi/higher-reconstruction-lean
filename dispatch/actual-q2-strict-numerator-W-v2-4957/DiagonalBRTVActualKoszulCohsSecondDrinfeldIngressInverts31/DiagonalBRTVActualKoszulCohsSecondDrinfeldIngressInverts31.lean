import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldStrictNumeratorInvert31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftQuotientPre31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondPerfectConeLabelInvariant31

/-! Direct inversion of the second denominator on the actual Q₂.
A perfect cone for the genuine first class identifies the true
strict roof numerator cone as perfect. We push that original matrix
through both ingresses, not an arbitrary ConeOverClass; no h₂ is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u v w t

private theorem isIso_map_from_roofEq31
    {C : Type u} [CategoryTheory.Category.{v} C] {D : Type w} [CategoryTheory.Category.{t} D]
    (J : C ⥤ D) {T A B : C} (p : T ⟶ A) (g : T ⟶ B) (f : A ⟶ B)
    (hp : IsIso p) (hg : IsIso (J.map g)) (e : p ≫ f = g) :
    IsIso (J.map f) := by
  letI : IsIso p := hp
  letI : IsIso (J.map p) := inferInstance
  letI : IsIso (J.map g) := hg
  have ee : J.map p ≫ J.map f = J.map g :=
    (J.map_comp p f).symm.trans (congrArg (fun y : T ⟶ B => J.map y) e)
  have ef : J.map f = inv (J.map p) ≫ J.map g := by
    rw [← ee, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  exact Eq.mp (congrArg (fun y : J.obj A ⟶ J.obj B => IsIso y) ef.symm)
    (inferInstance : IsIso (inv (J.map p) ≫ J.map g))

variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)

theorem actualKoszulCohsSecondDrinfeldIngressInverts_of_RepresentedPerfectCone31
    (hW : ∀ {A B : actualKoszulFiniteProjectiveObj31 F} (f : Q₁.dg.Hom A B 0),
      actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁
        (show (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg) ⟶ ⟨B⟩ from f) →
      ∃ Z, Q₁.dg.ConeOverClass31 f Z ∧ nativeKoszulPerfectProjectiveLabel31 s Z) :
    (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁).IsInvertedBy
      (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂) := by
  intro A B f hf
  rcases A with ⟨A⟩
  rcases B with ⟨B⟩
  let J₁ := actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q₁
  let J₂ := actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂
  let x : J₁.obj A ⟶ J₁.obj B := f
  obtain ⟨T,p,g,hp,e⟩ := actualKoszulCohsFirstDrinfeldLiftDirectEveryArrowRoof31 Q₁ a h₁ x
  have hi : IsIso (J₁.map p) := actualKoszulCohsFirstDrinfeldLiftStrictDirectQuasiIsIso31 Q₁ p hp
  have hc := actualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31 Q₁ g
  have hx : Q₁.dg.ConeOverClass31 x (actualKoszulCohsProjectiveCone31 g) :=
    Table.coneOverClass_of_roofIso31 (J₁.map p) (J₁.map g) x e hi hc
  have hZ : nativeKoszulPerfectProjectiveLabel31 s (actualKoszulCohsProjectiveCone31 g) :=
    (actualKoszulCohsSecondDrinfeldExistsPerfectCone_iff31 s Q₁ a h₁ x hx).mp (hW x hf)
  have hg : IsIso (J₂.map (J₁.map g)) :=
    actualKoszulCohsSecondDrinfeldStrictNumeratorIsIso31 s Q₁ Q₂ g hZ
  exact isIso_map_from_roofEq31 J₂ (J₁.map p) (J₁.map g) x hi hg e

#print axioms actualKoszulCohsSecondDrinfeldIngressInverts_of_RepresentedPerfectCone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
