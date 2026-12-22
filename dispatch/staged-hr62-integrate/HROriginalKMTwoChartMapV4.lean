import HROriginalKMTwoChartGlue
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Original structural arrows out of a native two-chart gluing

The common comparison must be the original commutative square on both legs.
Gluing these arrows constructs a morphism. All three source inclusions have
their stated actual readbacks, including the common-open map.
-/

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue

universe u

noncomputable section

variable {W L R : Scheme.{u}} (f : W ⟶ L) (g : W ⟶ R)
variable {Z : Scheme.{u}} (l : L ⟶ Z) (r : R ⟶ Z) (h : f ≫ l = g ≫ r)

private def sides : (b : Bool) → side L R b ⟶ Z
  | false => l
  | true => r

include h in
private theorem descend_compatible (b : Bool) : leg f g b ≫ sides l r b = f ≫ l := by
  cases b
  · rfl
  · exact h.symm

section Descend

variable [IsOpenImmersion f] [IsOpenImmersion g]

def descend : glued f g ⟶ Z :=
  WidePushout.desc (f ≫ l) (sides l r) (descend_compatible f g l r h)

theorem descend_left : includeChart f g false ≫ descend f g l r h = l :=
  WidePushout.ι_desc (leg f g) (f ≫ l) (sides l r) (descend_compatible f g l r h) false

theorem descend_right : includeChart f g true ≫ descend f g l r h = r :=
  WidePushout.ι_desc (leg f g) (f ≫ l) (sides l r) (descend_compatible f g l r h) true

theorem descend_head : head f g ≫ descend f g l r h = f ≫ l :=
  WidePushout.head_desc (leg f g) (f ≫ l) (sides l r) (descend_compatible f g l r h)

end Descend

section Map

variable {W' L' R' : Scheme.{u}} (f' : W' ⟶ L') (g' : W' ⟶ R')
variable [IsOpenImmersion f'] [IsOpenImmersion g']
variable (α : W ⟶ W') (β : L ⟶ L') (γ : R ⟶ R')
variable (hL : f ≫ β = α ≫ f') (hR : g ≫ γ = α ≫ g')

include hL hR in
private theorem map_compatible :
    f ≫ β ≫ includeChart f' g' false = g ≫ γ ≫ includeChart f' g' true := by
  rw [← Category.assoc, ← Category.assoc, hL, hR]
  simp only [Category.assoc]
  exact (congrArg (fun x => α ≫ x) (common_chart_agrees f' g' false)).trans
    (congrArg (fun x => α ≫ x) (common_chart_agrees f' g' true)).symm

variable [IsOpenImmersion f] [IsOpenImmersion g]

def map : glued f g ⟶ glued f' g' :=
  descend f g (β ≫ includeChart f' g' false) (γ ≫ includeChart f' g' true)
    (map_compatible f g f' g' α β γ hL hR)

theorem map_left :
    includeChart f g false ≫ map f g f' g' α β γ hL hR = β ≫ includeChart f' g' false :=
  descend_left f g _ _ (map_compatible f g f' g' α β γ hL hR)

theorem map_right :
    includeChart f g true ≫ map f g f' g' α β γ hL hR = γ ≫ includeChart f' g' true :=
  descend_right f g _ _ (map_compatible f g f' g' α β γ hL hR)

theorem map_head : head f g ≫ map f g f' g' α β γ hL hR = α ≫ head f' g' := by
  unfold map
  rw [descend_head, ← Category.assoc, hL, Category.assoc]
  exact congrArg (fun x => α ≫ x) (common_chart_agrees f' g' false)

end Map

end

end AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue

open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue

#print axioms descend_left
#print axioms descend_right
#print axioms descend_head
#print axioms map_left
#print axioms map_right
#print axioms map_head
