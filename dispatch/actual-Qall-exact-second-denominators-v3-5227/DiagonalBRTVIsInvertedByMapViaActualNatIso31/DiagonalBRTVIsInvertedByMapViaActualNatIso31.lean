import HigherReconstruction.DiagonalBRTVIsInvertedByActualNatIso31

/-! Inversion along a functor image and the same actual natural
iso, done before instantiating large Hom carriers. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe a b c d
variable {A : Type a} {B : Type b} {C : Type c} {D : Type d}
variable [_root_.CategoryTheory.Category A] [_root_.CategoryTheory.Category B]
  [_root_.CategoryTheory.Category C] [_root_.CategoryTheory.Category D]

theorem mapIsInvertedByViaActualNatIso31
    (W : MorphismProperty A) (P : A ⥤ B) (J : B ⥤ D) (G : A ⥤ C) (K : C ⥤ D)
    (e : P ⋙ J ≅ G ⋙ K)
    (h : ∀ {X Y : A} (f : X ⟶ Y), W f → IsIso (K.map (G.map f))) :
    (W.map P).IsInvertedBy J :=
  (MorphismProperty.IsInvertedBy.map_iff W P J).mpr
    (isInvertedByOfActualNatIso31 W e (fun _ _ f hf => h f hf))

#print axioms mapIsInvertedByViaActualNatIso31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
