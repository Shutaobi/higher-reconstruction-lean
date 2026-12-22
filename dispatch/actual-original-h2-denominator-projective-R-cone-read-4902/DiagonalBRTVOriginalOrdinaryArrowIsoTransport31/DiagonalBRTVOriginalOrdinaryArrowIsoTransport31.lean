import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Equivalence

/-! Transport an actual ordinary arrow square, fixing all four
objects before passing to the comma category. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe c d u v
variable {C : Type c} {D : Type d} [CategoryTheory.Category.{u} C] [CategoryTheory.Category.{v} D]

def originalArrowIsoOfNatIso31 {G H : C ⥤ D} (e : G ≅ H) {A B : C} (f : A ⟶ B) :
    Arrow.mk (G.map f) ≅ Arrow.mk (H.map f) :=
  Arrow.isoMk' (G.map f) (H.map f) (e.app A) (e.app B) (e.hom.naturality f).symm

def originalMapArrowIso31 (G : C ⥤ D) {A B U V : C} {f : A ⟶ B} {g : U ⟶ V}
    (e : Arrow.mk f ≅ Arrow.mk g) : Arrow.mk (G.map f) ≅ Arrow.mk (G.map g) := by
  let i : A ≅ U := Arrow.leftFunc.mapIso e
  let j : B ≅ V := Arrow.rightFunc.mapIso e
  have h : i.hom ≫ g = f ≫ j.hom := Arrow.w e.hom
  exact Arrow.isoMk' (G.map f) (G.map g) (G.mapIso i) (G.mapIso j)
    (by simpa only [Functor.mapIso_hom,Functor.map_comp] using congrArg (fun z : A ⟶ V => G.map z) h)

def originalReflectArrowIso31 (G : C ⥤ D) [G.Full] [G.Faithful]
    {A B U V : C} {f : A ⟶ B} {g : U ⟶ V}
    (e : Arrow.mk (G.map f) ≅ Arrow.mk (G.map g)) : Arrow.mk f ≅ Arrow.mk g := by
  let i : G.obj A ≅ G.obj U := Arrow.leftFunc.mapIso e
  let j : G.obj B ≅ G.obj V := Arrow.rightFunc.mapIso e
  let i' := G.preimageIso i
  let j' := G.preimageIso j
  refine Arrow.isoMk' f g i' j' (G.map_injective ?_)
  simp only [Functor.map_comp]
  change G.map (G.preimage i.hom) ≫ G.map g = G.map f ≫ G.map (G.preimage j.hom)
  rw [Functor.map_preimage,Functor.map_preimage]
  exact Arrow.w e.hom

#print axioms originalArrowIsoOfNatIso31
#print axioms originalMapArrowIso31
#print axioms originalReflectArrowIso31
end HigherReconstruction.PointRecovery.Morita
end
