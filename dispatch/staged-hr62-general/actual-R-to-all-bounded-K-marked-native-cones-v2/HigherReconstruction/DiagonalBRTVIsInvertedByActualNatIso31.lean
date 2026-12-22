import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.Whiskering

/-! Move inversion through a genuine natural iso of ordinary
functors, before specializing either localization category. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe a b
variable {S : Type a} {T : Type b}
variable [_root_.CategoryTheory.Category S] [_root_.CategoryTheory.Category T]

theorem isInvertedByOfActualNatIso31 {F G : S ⥤ T} (W : MorphismProperty S) (e : F ≅ G)
    (h : W.IsInvertedBy G) : W.IsInvertedBy F := by
  intro A B f hf
  let a := e.app A
  let b := e.app B
  letI : IsIso (G.map f) := h f hf
  have hn : F.map f ≫ b.hom = a.hom ≫ G.map f := e.hom.naturality f
  have eq : F.map f = a.hom ≫ G.map f ≫ b.inv := by
    calc
      _ = (F.map f ≫ b.hom) ≫ b.inv := by
        rw [Category.assoc,b.hom_inv_id,Category.comp_id]
      _ = (a.hom ≫ G.map f) ≫ b.inv := congrArg (fun v : F.obj A ⟶ G.obj B => v ≫ b.inv) hn
      _ = _ := Category.assoc _ _ _
  exact eq.symm ▸ (inferInstanceAs (IsIso (a.hom ≫ G.map f ≫ b.inv)))

#print axioms isInvertedByOfActualNatIso31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
