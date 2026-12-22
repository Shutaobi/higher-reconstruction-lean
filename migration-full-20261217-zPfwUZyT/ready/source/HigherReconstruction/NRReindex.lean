import HigherReconstruction.HHPeriodDGDescent

/-!
# The actual isomorphism giving a fixed object map for descent

Here `mul a b` applies a first. Reindex the *graded* target functor
by the geometric isomorphism n from the desired objects to those of
the available lift, with no replacement of any raw enhancement.
-/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
universe u v w
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D : Cat.{u} U}
  {X Y : O} {f g : O → U}

def IsoTriangles (D : Cat.{u} U) : Prop :=
  ∀ {X Y Z A B C : U} (i : D.Iso X A 0) (j : D.Iso Y B 0) (k : D.Iso Z C 0)
    {a : D.Hom A B} {b : D.Hom B C} {c : D.Hom C A}, D.Triangle a b c →
    D.Triangle (D.mul (D.mul i.hom a) j.inv) (D.mul (D.mul j.hom b) k.inv)
      (D.mul (D.mul k.hom c) i.inv)

theorem IsoTriangles.full (h : D.IsoTriangles) (P : U → Prop) : (D.full P).IsoTriangles := by
  intro X Y Z A B C i j k a b c t
  exact D.full_triangle (h ((D.includeFull P).iso i) ((D.includeFull P).iso j)
    ((D.includeFull P).iso k) t.dist)

namespace Functor
variable (G : Functor V D g) (n : ∀ X, D.Iso (f X) (g X) 0)

def redirect {X Y : O} : V.Hom X Y →+ D.Hom (f X) (f Y) where
  toFun a := D.mul (D.mul (n X).hom (G.map a)) (n Y).inv
  map_zero' := by rw [map_zero,D.mul_zero,D.zero_mul]
  map_add' a b := by rw [map_add,D.mul_add,D.add_mul]

theorem redirect_square (a : V.Hom X Y) :
    D.mul (G.redirect n a) (n Y).hom = D.mul (n X).hom (G.map a) := by
  change D.mul (D.mul (D.mul _ _) (n Y).inv) (n Y).hom = _
  rw [D.assoc,(n Y).right,D.mul_one]

def redirectFunctor (h : D.IsoTriangles) : Functor V D f where
  map := G.redirect n
  grade := by
    intro X Y i a ha
    exact D.mul_mem' (D.mul_mem (n X).grade (G.grade ha)) (n Y).cog (by omega)
  one X := by
    change D.mul (D.mul (n X).hom (G.map _)) (n X).inv = _
    rw [G.one,D.mul_one,(n X).left]
  mul := by
    intro X Y Z a b
    change D.mul (D.mul (n X).hom (G.map (V.mul a b))) (n Z).inv =
      D.mul (G.redirect n a) (D.mul (D.mul (n Y).hom (G.map b)) (n Z).inv)
    rw [G.mul,← D.assoc (G.redirect n a),← D.assoc (G.redirect n a),
      G.redirect_square n]
    simp only [D.assoc]
  tri := by
    intro X Y Z a b c t
    exact h (n X) (n Y) (n Z) (G.tri t)

theorem redirect_map (h : D.IsoTriangles) (a : V.Hom X Y) :
    (G.redirectFunctor n h).map a = G.redirect n a := rfl

variable {G} {q : Functor C V id} {F : Functor C D f}

theorem redirect_strict (h : D.IsoTriangles) (m : Natural F (q.follow G)) :
    Factors q F (G.redirectFunctor (fun X => m.iso X) h) := by
  intro X Y x
  change D.mul (D.mul (m.iso X).hom (G.map (q.map x))) (m.iso Y).inv = _
  rw [← q.follow_map G,← m.square,D.assoc,(m.iso Y).left,D.mul_one]

end Functor
end HigherReconstruction.Periodic.Cat
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.Periodic.Cat.IsoTriangles
#print axioms HigherReconstruction.Periodic.Cat.IsoTriangles.full
#print axioms HigherReconstruction.Periodic.Cat.Functor.redirect
#print axioms HigherReconstruction.Periodic.Cat.Functor.redirect_square
#print axioms HigherReconstruction.Periodic.Cat.Functor.redirectFunctor
#print axioms HigherReconstruction.Periodic.Cat.Functor.redirect_map
#print axioms HigherReconstruction.Periodic.Cat.Functor.redirect_strict
