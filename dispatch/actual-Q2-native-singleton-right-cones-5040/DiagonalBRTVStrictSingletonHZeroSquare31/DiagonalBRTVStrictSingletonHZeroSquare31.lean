import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroComp31

/-! Two literal singleton routes with the same label map.  Equality
of the actual composites on homogeneous entries descends to the
corresponding natural comparison in H⁰ without any fullness assumption. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open DiagonalClasses (cls exacts onH onH_cls)
universe u v w t z h
variable {k : Type u} [Field k]
variable {S : Type w} {T : Type t} {U : Type z} {V : Type h}
variable {L : Table.{u,v,w} k S} {P : Table.{u,v,t} k T}
variable {Q : Table.{u,v,z} k U} {M : Table.{u,v,h} k V}
variable {a : S → T} {j : S → U} {b : T → V} {i : U → V}

def strictSingletonHZeroSquare31
    (e : ∀ A, i (j A) = b (a A))
    (I : StrictConeFunctor31 L P a) (K : StrictConeFunctor31 P M b)
    (J : StrictConeFunctor31 L Q j) (N : StrictConeFunctor31 Q M i)
    (r : ∀ A B n (x : (L.hom A B).X n),
      HEq ((K.map (a A) (a B)).app n ((I.map A B).app n x))
        ((N.map (j A) (j B)).app n ((J.map A B).app n x))) :
    closedHZeroReadbackFunctor31 I.toCohsDgReadback31.toClosedHZeroReadback31 ⋙
        closedHZeroReadbackFunctor31 K.toCohsDgReadback31.toClosedHZeroReadback31 ≅
      closedHZeroReadbackFunctor31 J.toCohsDgReadback31.toClosedHZeroReadback31 ⋙
        closedHZeroReadbackFunctor31 N.toCohsDgReadback31.toClosedHZeroReadback31 := by
  let JA := closedHZeroReadbackFunctor31 I.toCohsDgReadback31.toClosedHZeroReadback31
  let KA := closedHZeroReadbackFunctor31 K.toCohsDgReadback31.toClosedHZeroReadback31
  let JB := closedHZeroReadbackFunctor31 J.toCohsDgReadback31.toClosedHZeroReadback31
  let KB := closedHZeroReadbackFunctor31 N.toCohsDgReadback31.toClosedHZeroReadback31
  change JA ⋙ KA ≅ JB ⋙ KB
  let lab : V → OriginalHZeroObj31 M := fun T => ⟨T⟩
  refine NatIso.ofComponents (fun A => eqToIso (congrArg lab (e A.val).symm)) ?_
  intro A B f
  obtain ⟨x,rfl⟩ := (exacts (L.hom A.val B.val) 0).mkQ_surjective f
  let X := b (a A.val)
  let Y := b (a B.val)
  let X' := i (j A.val)
  let Y' := i (j B.val)
  have eA : X = X' := (e A.val).symm
  have eB : Y = Y' := (e B.val).symm
  have ht : ∀ (P₁ Q₁ : V) (e₁ : X = P₁) (e₂ : Y = Q₁)
      (l : DiagonalClasses.cycles (M.hom X Y) 0)
      (m : DiagonalClasses.cycles (M.hom P₁ Q₁) 0), HEq l.val m.val →
      (show lab X ⟶ lab Q₁ from cls (M.hom X Y) 0 l ≫ eqToHom (congrArg lab e₂)) =
      eqToHom (congrArg lab e₁) ≫ cls (M.hom P₁ Q₁) 0 m := by
    intro P₁ Q₁ e₁ e₂ l m hg
    cases e₁
    cases e₂
    have he : l = m := Subtype.ext (eq_of_heq hg)
    cases he
    exact (CategoryTheory.Category.comp_id _).trans (CategoryTheory.Category.id_comp _).symm
  change onH (K.map (a A.val) (a B.val)) 0
      (onH (I.map A.val B.val) 0 (cls (L.hom A.val B.val) 0 x)) ≫
      eqToHom (congrArg lab eB) =
    eqToHom (congrArg lab eA) ≫
      onH (N.map (j A.val) (j B.val)) 0
        (onH (J.map A.val B.val) 0 (cls (L.hom A.val B.val) 0 x))
  simp only [onH_cls]
  exact ht X' Y' eA eB _ _ (r A.val B.val 0 x.val)

#print axioms strictSingletonHZeroSquare31
end HigherReconstruction.PointRecovery.Morita.Table
end
