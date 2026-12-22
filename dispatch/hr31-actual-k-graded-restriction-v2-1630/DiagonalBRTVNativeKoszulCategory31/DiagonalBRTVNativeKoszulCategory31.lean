import HigherReconstruction.DiagonalBRTVNativeKRestrictionGraded31
import Mathlib.CategoryTheory.Localization.Construction

/-! Strict bounded modules over the actual affine Koszul algebra K(P,F).
The free degree-minus-one generator acts by h with h²=0 and d(h)=F.
Composition is composition on the very same P-cochains. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxHeartbeats 800000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

structure KoszulBounded31 (F : P k I) where
  base : BoundedCoh (P k I)
  action : Fibre.KoszulGradedAction31 base F

abbrev KoszulHom31 (A B : KoszulBounded31 F) :=
  { f : Chain A.base.cochain B.base.cochain //
      ∀ i (z : A.base.cochain.X i),
        f.app (target i (-1)) (A.action.h i z) = B.action.h i (f.app i z) }

namespace KoszulBounded31
variable {A B C : KoszulBounded31 F}

theorem hom_ext31 {f g : KoszulHom31 A B}
    (h : ∀ i (z : A.base.cochain.X i), f.val.app i z = g.val.app i z) : f = g := by
  apply Subtype.ext
  have ha : f.val.app = g.val.app := funext fun i => LinearMap.ext (h i)
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      cases f with
      | mk f hdf =>
        cases g with
        | mk g hdg =>
          have e : f = g := ha
          subst g
          rfl

def homId31 (A : KoszulBounded31 F) : KoszulHom31 A A :=
  ⟨Chain.id A.base.cochain,fun _ _ => rfl⟩

def homComp31 (g : KoszulHom31 B C) (f : KoszulHom31 A B) : KoszulHom31 A C :=
  ⟨Chain.comp g.val f.val,by
    intro i z
    exact (congrArg (g.val.app (target i (-1))) (f.property i z)).trans
      (g.property i (f.val.app i z))⟩

instance category31 : Category.{u} (KoszulBounded31 F) where
  Hom := KoszulHom31
  id := homId31
  comp f g := homComp31 g f
  id_comp _ := hom_ext31 fun _ _ => rfl
  comp_id _ := hom_ext31 fun _ _ => rfl
  assoc _ _ _ := hom_ext31 fun _ _ => rfl

theorem hom_comp_app31 (f : A ⟶ B) (g : B ⟶ C) (i : ℤ) (z : A.base.cochain.X i) :
    (f ≫ g : A ⟶ C).val.app i z = g.val.app i (f.val.app i z) := rfl

/-- Isomorphisms on the genuine underlying cohomology, in all degrees. -/
def quasi31 (F : P k I) : MorphismProperty (KoszulBounded31 F) :=
  fun _ _ f => Quasi f.val

abbrev derived31 (F : P k I) := (quasi31 F).Localization

abbrev q31 (F : P k I) : KoszulBounded31 F ⥤ derived31 F := (quasi31 F).Q

theorem q31_inverts : (quasi31 F).IsInvertedBy (q31 F) := (quasi31 F).Q_inverts

#print axioms hom_ext31
#print axioms category31
#print axioms hom_comp_app31
#print axioms q31_inverts
end KoszulBounded31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
