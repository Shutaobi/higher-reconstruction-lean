import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondPerfectLabelsExact31
import HigherReconstruction.DiagonalBRTVNativeConeTestUniqueClass31

/-! The second perfect predicate does not depend on the choice
of actual represented Q₁ cone of the same H⁰ arrow. Use the
original R-perfect label test and the actual cone Match
rather than an objectwise substitute. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))

include a h₁ in
theorem actualKoszulCohsSecondDrinfeldPerfectLabel_match_iff31
    {A B : actualKoszulFiniteProjectiveObj31 F} (m : Q₁.dg.Match A B) :
    nativeKoszulPerfectProjectiveLabel31 s A ↔ nativeKoszulPerfectProjectiveLabel31 s B := by
  let E := actualKoszulCohsFirstDrinfeldToREquiv31 s Q₁ a h₁
  let i := E.functor.mapIso (Table.originalHZeroMatchIso31 Q₁.dg m)
  exact (actualKoszulCohsSecondDrinfeldPerfectLabel_iff31 s Q₁ a h₁ A).trans
    ((firstDerivedPerfect31_iff_of_iso i).trans
      (actualKoszulCohsSecondDrinfeldPerfectLabel_iff31 s Q₁ a h₁ B).symm)

include a h₁ in
theorem actualKoszulCohsSecondDrinfeldPerfectConeLabel_iff31
    {A B Z Z' : actualKoszulFiniteProjectiveObj31 F} (f : Q₁.dg.Hom A B 0)
    (h : Q₁.dg.ConeOverClass31 f Z) (h' : Q₁.dg.ConeOverClass31 f Z') :
    nativeKoszulPerfectProjectiveLabel31 s Z ↔ nativeKoszulPerfectProjectiveLabel31 s Z' := by
  obtain ⟨m⟩ := Table.coneOverClass_match31 f h h'
  exact actualKoszulCohsSecondDrinfeldPerfectLabel_match_iff31 s Q₁ a h₁ m

include a h₁ in
theorem actualKoszulCohsSecondDrinfeldExistsPerfectCone_iff31
    {A B Z : actualKoszulFiniteProjectiveObj31 F} (f : Q₁.dg.Hom A B 0)
    (h : Q₁.dg.ConeOverClass31 f Z) :
    (∃ Z', Q₁.dg.ConeOverClass31 f Z' ∧ nativeKoszulPerfectProjectiveLabel31 s Z') ↔
      nativeKoszulPerfectProjectiveLabel31 s Z := by
  constructor
  · rintro ⟨Z',h',hp⟩
    exact (actualKoszulCohsSecondDrinfeldPerfectConeLabel_iff31 s Q₁ a h₁ f h h').mpr hp
  · exact fun hp => ⟨Z,h,hp⟩

#print axioms actualKoszulCohsSecondDrinfeldPerfectLabel_match_iff31
#print axioms actualKoszulCohsSecondDrinfeldPerfectConeLabel_iff31
#print axioms actualKoszulCohsSecondDrinfeldExistsPerfectCone_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
