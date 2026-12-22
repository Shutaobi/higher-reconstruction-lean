import HigherReconstruction.HHPeriodIntrinsic

/-!
# Equality of ordinary Verdier roofs

The additional structural input here is the equality part of the usual
right calculus of fractions: two presentations of a single morphism
admit a common refinement. It is only used to descend an arbitrary
zigzag between perfect categories. The earlier localized comparison
with a periodic algebra needed only existence of roofs and inversion.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D W : Cat.{u} U}
  {f : O → U} {F : Functor C D f} {q : Functor C V id} {r : Functor D W id}
  {J : Functor V W f} {X Y Z : O} {T : U} {i : ℤ}


def CommonRefinement (q : Functor C V id) (P : O → Prop) : Prop :=
  ∀ {X Y Z T : O} {i : ℤ} {s : C.Hom Z X} {t : C.Hom T X}
    {a : C.Hom Z Y} {b : C.Hom T Y} {u : V.Hom X Y},
    C.Den P s → C.Den P t → a ∈ C.W Z Y i → b ∈ C.W T Y i → u ∈ V.W X Y i →
    V.mul (q.map s) u = q.map a → V.mul (q.map t) u = q.map b →
    ∃ (I : O) (f : C.Hom I Z) (g : C.Hom I T),
      f ∈ C.W I Z 0 ∧ g ∈ C.W I T 0 ∧ C.Den P (C.mul f s) ∧
      C.mul f s = C.mul g t ∧ C.mul f a = C.mul g b

theorem den_one (cones : C.Cones) (X : O) : C.Den C.Intrinsic (C.one X) := by
  obtain ⟨Z,b,c,t⟩ := cones _ (C.one_mem X)
  have z := t.cone_zero (Iso.refl C X) rfl
  exact ⟨Z,b,c,t,fun _ => ⟨0,fun _ _ _ _ => C.to_zero z _⟩⟩

theorem CommonRefinement.kill (c : CommonRefinement q C.Intrinsic)
    (cones : C.Cones) {a : C.Hom X Y} (ha : a ∈ C.W X Y i) (h : q.map a = 0) :
    ∃ (Z : O) (s : C.Hom Z X), C.Den C.Intrinsic s ∧ C.mul s a = 0 := by
  have u := den_one cones X
  obtain ⟨I,s,t,_,_,p,_,e⟩ := c u u ha (C.W X Y i).zero_mem (V.W X Y i).zero_mem
    (by rw [V.mul_zero,h]) (by rw [V.mul_zero,map_zero])
  rw [C.mul_one] at p
  rw [C.mul_zero] at e
  exact ⟨I,s,p,e⟩

theorem RoofCalculus.zero_iff (v : RoofCalculus q C.Intrinsic)
    (c : CommonRefinement q C.Intrinsic) (cones : C.Cones)
    {a : C.Hom X Y} (ha : a ∈ C.W X Y i) :
    q.map a = 0 ↔ ∃ (Z : O) (s : C.Hom Z X), C.Den C.Intrinsic s ∧ C.mul s a = 0 := by
  refine ⟨c.kill cones ha,?_⟩
  rintro ⟨Z,s,p,e⟩
  obtain ⟨x,hx⟩ := v.invert p
  apply x.cancel_zero
  rw [hx,← q.mul,e,map_zero]

end Cat

end HigherReconstruction.Periodic
