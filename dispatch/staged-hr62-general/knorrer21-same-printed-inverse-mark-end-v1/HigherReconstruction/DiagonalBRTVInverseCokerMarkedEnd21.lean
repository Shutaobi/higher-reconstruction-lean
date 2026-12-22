import HigherReconstruction.DiagonalBRTVRouteHZeroInverseOfEta21

/-! Ordinary comparison at a fixed marked arrow. Given the forward Coker,
its specified inverse law, and a specified marked isomorphism, use exactly
that component to compare endomorphisms. -/
namespace HigherReconstruction.PointRecovery.Morita
open _root_.CategoryTheory
universe u v w z
variable {C : Type u} {D : Type v}
variable [_root_.CategoryTheory.Category.{w} C] [_root_.CategoryTheory.Category.{z} D]
variable (F : C ⥤ D) (G : D ⥤ C) (e : F ⋙ G ≅ 𝟭 C)
variable {X : C} {Y : D} (a : F.obj X ≅ Y)

def inverseCokerMarkedIso21 : G.obj Y ≅ X :=
  (G.mapIso a).symm ≪≫ e.app X

theorem inverseCokerMarkedIso_arrow21 (f : F.obj X ⟶ Y) (hf : a.hom = f) :
    G.map f ≫ (inverseCokerMarkedIso21 F G e a).hom = e.hom.app X := by
  rw [← hf]
  change G.map a.hom ≫ (G.map a.inv ≫ e.hom.app X) = e.hom.app X
  rw [← _root_.CategoryTheory.Category.assoc, ← G.map_comp, a.hom_inv_id,
    G.map_id, _root_.CategoryTheory.Category.id_comp]

def inverseCokerMarkedPushEnd21 (f : X ⟶ X) : Y ⟶ Y :=
  a.inv ≫ (F.map f ≫ a.hom)

def inverseCokerMarkedPullEnd21 (g : Y ⟶ Y) : X ⟶ X :=
  (inverseCokerMarkedIso21 F G e a).inv ≫
    (G.map g ≫ (inverseCokerMarkedIso21 F G e a).hom)

theorem inverseCokerMarkedPullPushEnd21 (f : X ⟶ X) :
    inverseCokerMarkedPullEnd21 F G e a (inverseCokerMarkedPushEnd21 F a f) = f := by
  let i := e.app X
  have hc (q : G.obj (F.obj X) ⟶ X) : G.map a.hom ≫ (G.map a.inv ≫ q) = q := by
    rw [← _root_.CategoryTheory.Category.assoc, ← G.map_comp, a.hom_inv_id,
      G.map_id, _root_.CategoryTheory.Category.id_comp]
  have hn : G.map (F.map f) ≫ i.hom = i.hom ≫ f := e.hom.naturality f
  change (i.inv ≫ G.map a.hom) ≫
    (G.map (a.inv ≫ (F.map f ≫ a.hom)) ≫ (G.map a.inv ≫ i.hom)) = f
  calc
    _ = i.inv ≫ (G.map a.hom ≫ (G.map a.inv ≫
          (G.map (F.map f) ≫ (G.map a.hom ≫ (G.map a.inv ≫ i.hom))))) := by
      simp only [Functor.map_comp, _root_.CategoryTheory.Category.assoc]
    _ = i.inv ≫ (G.map (F.map f) ≫ i.hom) := by
      rw [hc i.hom, hc (G.map (F.map f) ≫ i.hom)]
    _ = i.inv ≫ (i.hom ≫ f) := congrArg (fun q => i.inv ≫ q) hn
    _ = f := by rw [← _root_.CategoryTheory.Category.assoc, i.inv_hom_id,
      _root_.CategoryTheory.Category.id_comp]

#print axioms inverseCokerMarkedIso21
#print axioms inverseCokerMarkedIso_arrow21
#print axioms inverseCokerMarkedPushEnd21
#print axioms inverseCokerMarkedPullEnd21
#print axioms inverseCokerMarkedPullPushEnd21
end HigherReconstruction.PointRecovery.Morita
