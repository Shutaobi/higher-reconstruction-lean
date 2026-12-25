import HigherReconstruction.KMRoute
import HigherReconstruction.DiagonalBRTVRouteHZeroObjectMatch31

/- Glue the actual H⁰ functor of the specified dg route to marked
   arrows. An ordinary object match alone would not prove this. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open CategoryTheory
universe u v w z
private theorem reverseIsoWithSquares85 {C : Type u} {D : Type v}
    [CategoryTheory.Category C] [CategoryTheory.Category D]
    (E : C ≌ D) {J : Type z} {x : D} {y : C}
    (a : J → (x ⟶ x)) (b : J → (y ⟶ y))
    (e : E.inverse.obj x ≅ y)
    (h : ∀ j, E.inverse.map (a j) ≫ e.hom = e.hom ≫ b j) :
    ∃ i : E.functor.obj y ≅ x, ∀ j,
      E.functor.map (b j) ≫ i.hom = i.hom ≫ a j := by
  refine ⟨(E.functor.mapIso e.symm).trans (E.counitIso.app x), ?_⟩
  intro j
  have he : b j ≫ e.inv = e.inv ≫ E.inverse.map (a j) := by
    apply (cancel_epi e.hom).mp
    calc
      e.hom ≫ (b j ≫ e.inv) = (e.hom ≫ b j) ≫ e.inv := (Category.assoc _ _ _).symm
      _ = (E.inverse.map (a j) ≫ e.hom) ≫ e.inv := by rw [h j]
      _ = E.inverse.map (a j) := by simp
      _ = e.hom ≫ (e.inv ≫ E.inverse.map (a j)) := by simp
  change E.functor.map (b j) ≫ (E.functor.map e.inv ≫ E.counitIso.hom.app x) =
    (E.functor.map e.inv ≫ E.counitIso.hom.app x) ≫ a j
  calc
    _ = E.functor.map (b j ≫ e.inv) ≫ E.counitIso.hom.app x := by
      rw [Functor.map_comp, Category.assoc]
    _ = E.functor.map (e.inv ≫ E.inverse.map (a j)) ≫ E.counitIso.hom.app x :=
      congrArg (fun t => E.functor.map t ≫ E.counitIso.hom.app x) he
    _ = E.functor.map e.inv ≫ (E.functor.map (E.inverse.map (a j)) ≫
          E.counitIso.hom.app x) := by rw [Functor.map_comp, Category.assoc]
    _ = E.functor.map e.inv ≫ (E.counitIso.hom.app x ≫ a j) :=
      congrArg (fun t => E.functor.map e.inv ≫ t) (E.counitIso.hom.naturality (a j))
    _ = _ := (Category.assoc _ _ _).symm

set_option maxRecDepth 8500 in
set_option maxHeartbeats 1600000 in
theorem onArrowsOfActualRouteHZeroIso85
    {k : Type u} [Field k] {C D : Morita.Category.{u,u,w} k}
    (r : Route C D) {J : Type u} :
    ∀ (x : C.Obj) (y : D.Obj)
      (a : J → C.dg.Hom x x 0) (b : J → D.dg.Hom y y 0)
      (e : r.originalHZeroEquiv31.functor.obj ⟨x⟩ ≅ ⟨y⟩),
      (∀ j, r.originalHZeroEquiv31.functor.map
        (show (⟨x⟩ : Table.OriginalHZeroObj31 C.dg) ⟶ ⟨x⟩ from a j) ≫ e.hom =
          e.hom ≫ b j) → OnArrows r x y a b := by
  induction r with
  | @forward C D F =>
    intro x y a b e h
    let m := Table.match_of_originalHZeroIso31 D.dg e
    refine ⟨m, ?_⟩
    intro j
    apply (along_iff _ _ _).mpr
    have hm : Table.degreeZero m.f = e.hom := by
      simp only [m, Table.match_of_originalHZeroIso31, Table.degreeZero, DiagonalClasses.cls_pick]
    rw [hm]
    exact h j
  | symm r ih =>
    intro x y a b e h
    let E := r.originalHZeroEquiv31
    obtain ⟨i, hi⟩ := reverseIsoWithSquares85 E
      (x:=⟨x⟩) (y:=⟨y⟩) a b e h
    exact ih y x b a i hi
  | trans r s ihr ihs =>
    intro x z a b e h
    let E := r.originalHZeroEquiv31
    let f : J → (E.functor.obj ⟨x⟩ ⟶ E.functor.obj ⟨x⟩) :=
      fun j => E.functor.map (show (⟨x⟩ : Table.OriginalHZeroObj31 _) ⟶ ⟨x⟩ from a j)
    exact ⟨(E.functor.obj ⟨x⟩).val, f,
      ihr x _ a f (Iso.refl _) (by intro j; simp [f, E]),
      ihs _ z f b e h⟩

#print axioms onArrowsOfActualRouteHZeroIso85
end HigherReconstruction.PointRecovery.Morita.Assemble
end
