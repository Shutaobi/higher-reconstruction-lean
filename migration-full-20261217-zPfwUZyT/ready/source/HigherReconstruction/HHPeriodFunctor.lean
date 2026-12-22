import HigherReconstruction.HHPeriodTriangles

/-!
# Exact additive comparison on the graded Hom groups

Object maps are parameters. This makes the canonical Verdier quotient,
with its unchanged objects, and factorization through it strictly typed.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
structure Functor {O : Type v} {U : Type w} (C : Cat.{u} O) (D : Cat.{u} U) (f : O → U) where
  map {X Y : O} : C.Hom X Y →+ D.Hom (f X) (f Y)
  grade {X Y : O} {i : ℤ} {a : C.Hom X Y} :
    a ∈ C.W X Y i → map a ∈ D.W (f X) (f Y) i
  one (X : O) : map (C.one X) = D.one (f X)
  mul {X Y Z : O} (a : C.Hom X Y) (b : C.Hom Y Z) :
    map (C.mul a b) = D.mul (map a) (map b)
  tri {X Y Z : O} {a : C.Hom X Y} {b : C.Hom Y Z} {c : C.Hom Z X} :
    C.Triangle a b c → D.Triangle (map a) (map b) (map c)

namespace Functor
variable {O : Type v} {U : Type w} {C : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  (F : Functor C D f) {X Y Z T : O}

def atDeg (X Y : O) (i : ℤ) : C.W X Y i →+ D.W (f X) (f Y) i where
  toFun a := ⟨F.map a.val,F.grade a.property⟩
  map_zero' := Subtype.ext (map_zero F.map)
  map_add' a b := Subtype.ext (map_add F.map a.val b.val)

theorem pre {a : C.Hom X Y} {s : ℤ} (ha : a ∈ C.W X Y s)
    (Z : O) (i j : ℤ) (e : s+i=j) (b : C.W Y Z i) :
    F.atDeg X Z j (C.pre ha Z i j e b) =
      D.pre (F.grade ha) (f Z) i j e (F.atDeg Y Z i b) :=
  Subtype.ext (F.mul _ _)

theorem post {b : C.Hom Y Z} {s : ℤ} (hb : b ∈ C.W Y Z s)
    (X : O) (i j : ℤ) (e : i+s=j) (a : C.W X Y i) :
    F.atDeg X Z j (C.post hb X i j e a) =
      D.post (F.grade hb) (f X) i j e (F.atDeg X Y i a) :=
  Subtype.ext (F.mul _ _)

def iso {i : ℤ} (e : C.Iso X Y i) : D.Iso (f X) (f Y) i :=
  ⟨F.map e.hom,F.map e.inv,F.grade e.grade,F.grade e.cog,
    by rw [← F.mul,e.left,F.one],by rw [← F.mul,e.right,F.one]⟩

include F in
theorem preimage {P : U → Prop} (h : D.Thick P) : C.Thick (P ∘ f) := by
  constructor
  · intro A B s i p hi hp split hB
    exact h.split (F.grade hi) (F.grade hp) (by rw [← F.mul,split,F.one]) hB
  · intro A B J a b c tri
    exact h.cone (F.tri tri)

theorem faithful_at {i : ℤ} (h : Function.Injective (F.atDeg X Y i))
    {a : C.Hom X Y} (ha : a ∈ C.W X Y i) (e : F.map a = 0) : a = 0 := by
  have z : (⟨a,ha⟩ : C.W X Y i) = 0 :=
    (inj_iff _).mp h _ (Subtype.ext e)
  exact congrArg Subtype.val z

theorem full_at {i : ℤ} (h : Function.Surjective (F.atDeg X Y i))
    {a : D.Hom (f X) (f Y)} (ha : a ∈ D.W (f X) (f Y) i) :
    ∃ b ∈ C.W X Y i, F.map b = a := by
  obtain ⟨b,hb⟩ := h ⟨a,ha⟩
  exact ⟨b.val,b.property,congrArg Subtype.val hb⟩

def Comparison (all : Bool) (X Y : O) : Prop :=
  Range all (fun i => Function.Bijective (F.atDeg X Y i))

end Functor
end Cat

end HigherReconstruction.Periodic
