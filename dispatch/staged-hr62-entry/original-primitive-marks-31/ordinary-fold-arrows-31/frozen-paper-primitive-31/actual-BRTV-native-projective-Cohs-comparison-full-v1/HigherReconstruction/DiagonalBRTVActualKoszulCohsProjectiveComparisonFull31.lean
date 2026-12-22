import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveRefinedRoof31

/-! The local comparison is full: each original q31 roof is refined
inside the actual termwise projective category, then its denominator
is inverted by that localization, with both endpoint maps retained. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

theorem actualKoszulCohsProjectiveComparison_fullOnQ31 (a : Affine F)
    {A B : actualKoszulFiniteProjectiveObj31 F}
    (x : (actualKoszulCohsProjectiveComparison31 F).obj ((actualKoszulCohsProjectiveQ31 F).obj A) ⟶
      (actualKoszulCohsProjectiveComparison31 F).obj ((actualKoszulCohsProjectiveQ31 F).obj B)) :
    ∃ y : (actualKoszulCohsProjectiveQ31 F).obj A ⟶ (actualKoszulCohsProjectiveQ31 F).obj B,
      (actualKoszulCohsProjectiveComparison31 F).map y = x := by
  let J := actualKoszulCohsProjectiveComparison31 F
  let Q := actualKoszulCohsProjectiveQ31 F
  let e := eqToIso (actualKoszulCohsProjectiveComparison_fac31 F)
  let u (X : actualKoszulFiniteProjectiveObj31 F) : J.obj (Q.obj X) ≅ (q31 F).obj X.val := e.app X
  let x' : (q31 F).obj A.val ⟶ (q31 F).obj B.val := (u A).inv ≫ x ≫ (u B).hom
  have x'_read : (u A).hom ≫ x' = x ≫ (u B).hom := by simp [x']
  obtain ⟨T,s,g,hs,eq⟩ := actualKoszulCohsProjective_refinedRoof31 a x'
  let s' : T.val ⟶ A.val := s
  let g' : T.val ⟶ B.val := g
  have hn_s : J.map (Q.map s) ≫ (u A).hom = (u T).hom ≫ (q31 F).map s' := e.hom.naturality s
  have hn_g : J.map (Q.map g) ≫ (u B).hom = (u T).hom ≫ (q31 F).map g' := e.hom.naturality g
  have eq' : (q31 F).map s' ≫ x' = (q31 F).map g' := eq
  have h : J.map (Q.map s) ≫ x = J.map (Q.map g) := by
    apply (cancel_mono (u B).hom).mp
    calc
      (J.map (Q.map s) ≫ x) ≫ (u B).hom =
          (J.map (Q.map s) ≫ (u A).hom) ≫ x' := by
        rw [Category.assoc,Category.assoc,x'_read]
      _ = ((u T).hom ≫ (q31 F).map s') ≫ x' := by rw [hn_s]
      _ = (u T).hom ≫ (q31 F).map g' := by rw [Category.assoc,eq']
      _ = J.map (Q.map g) ≫ (u B).hom := hn_g.symm
  letI : IsIso (Q.map s) := (actualKoszulCohsProjectiveQuasi31 F).Q_inverts s hs
  refine ⟨inv (Q.map s) ≫ Q.map g,?_⟩
  change J.map (inv (Q.map s) ≫ Q.map g) = x
  rw [Functor.map_comp,Functor.map_inv,← h]
  simp

theorem actualKoszulCohsProjectiveComparison_full31 (a : Affine F)
    {X Y : actualKoszulCohsProjectiveDerived31 F}
    (x : (actualKoszulCohsProjectiveComparison31 F).obj X ⟶
      (actualKoszulCohsProjectiveComparison31 F).obj Y) :
    ∃ y : X ⟶ Y, (actualKoszulCohsProjectiveComparison31 F).map y = x := by
  obtain ⟨A,rfl⟩ :=
    (Localization.Construction.objEquiv (actualKoszulCohsProjectiveQuasi31 F)).surjective X
  obtain ⟨B,rfl⟩ :=
    (Localization.Construction.objEquiv (actualKoszulCohsProjectiveQuasi31 F)).surjective Y
  exact actualKoszulCohsProjectiveComparison_fullOnQ31 a x

#print axioms actualKoszulCohsProjectiveComparison_fullOnQ31
#print axioms actualKoszulCohsProjectiveComparison_full31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
