import HigherReconstruction.HHPeriodFiniteEnd

/-!
# Actual full subcategories and restriction of a linear equivalence

Objects are subtypes; morphisms and their grading are unchanged. The
distinguished triangles are exactly those coming from ambient triangles.
The predicate on objects need not be assumed triangulated or replete in
order to form the full graded subcategory.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} (C : Cat.{u} O) {X Y Z T : O}

def full (P : O → Prop) : Cat.{u} (Subtype P) where
  Hom X Y := C.Hom X.val Y.val
  add X Y := C.add X.val Y.val
  W X Y := C.W X.val Y.val
  one X := C.one X.val
  mul a b := C.mul a b
  one_mul a := C.one_mul a
  mul_one a := C.mul_one a
  assoc a b c := C.assoc a b c
  add_mul a b c := C.add_mul a b c
  mul_add a b c := C.mul_add a b c
  one_mem X := C.one_mem X.val
  mul_mem a b := C.mul_mem a b
  Dist a b c := C.Triangle a b c

instance fullEnriched {k : Type u} [Field k] [Enriched k C] (P : O → Prop) :
    Enriched k (C.full P) where
  scalar X Y := Enriched.scalar X.val Y.val (C:=C) (k:=k)
  weight := fun {X Y i} r {a} h => Enriched.weight (C:=C) (X:=X.val) (Y:=Y.val) (i:=i) r (a:=a) h
  smul_left r a b := Enriched.smul_left (C:=C) r a b
  smul_right r a b := Enriched.smul_right (C:=C) r a b

theorem full_triangle {P : O → Prop} {X Y Z : Subtype P} {a : C.Hom X.val Y.val}
    {b : C.Hom Y.val Z.val} {c : C.Hom Z.val X.val} (t : C.Triangle a b c) :
    (C.full P).Triangle (X:=X) (Y:=Y) (Z:=Z) a b c where
  dist := t
  ga := t.ga
  gb := t.gb
  gc := t.gc
  cov₁ T := t.cov₁ T.val
  cov₂ T := t.cov₂ T.val
  cov₃ T := t.cov₃ T.val
  ctr₁ T := t.ctr₁ T.val
  ctr₂ T := t.ctr₂ T.val
  ctr₃ T := t.ctr₃ T.val

def includeFull (P : O → Prop) : Functor (C.full P) C Subtype.val where
  map := AddMonoidHom.id _
  grade h := h
  one _ := rfl
  mul _ _ := rfl
  tri h := h.dist

def fullIso {P : O → Prop} {X Y : Subtype P} {i : ℤ}
    (a : C.Iso X.val Y.val i) : (C.full P).Iso X Y i :=
  ⟨a.hom,a.inv,a.grade,a.cog,a.left,a.right⟩

theorem include_ff (P : O → Prop) : (C.includeFull P).FullyFaithful :=
  fun _ _ _ => Function.bijective_id

end Cat

namespace Cat.Functor
variable {O : Type v} {U : Type w} {C : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  (F : Functor C D f) {X Y Z T : O}
variable {k : Type u} [Field k] [Enriched k C] [Enriched k D]

variable {P : O → Prop} {R : U → Prop}

def restrictedObj (f : O → U) (h : ∀ X, P X ↔ R (f X)) (X : Subtype P) : Subtype R :=
  ⟨f X.val,(h X.val).mp X.property⟩

def restrict (h : ∀ X, P X ↔ R (f X)) :
    Functor (C.full P) (D.full R) (restrictedObj f h) where
  map := F.map
  grade t := F.grade t
  one X := F.one X.val
  mul a b := F.mul a b
  tri t := D.full_triangle (F.tri t.dist)

variable {F}

theorem KLinear.restrict (l : F.KLinear k) (h : ∀ X, P X ↔ R (f X)) :
    (F.restrict h).KLinear k := fun r a => l r a

theorem Equivalence.restrict (e : F.Equivalence) (h : ∀ X, P X ↔ R (f X))
    (iso : ∀ {X Y : U}, D.Iso X Y 0 → (R X ↔ R Y)) : (F.restrict h).Equivalence := by
  refine ⟨fun X Y i => e.1 X.val Y.val i,?_⟩
  intro Y
  obtain ⟨X,⟨a⟩⟩ := e.2 Y.val
  have p : P X := (h X).mpr ((iso a).mpr Y.property)
  exact ⟨⟨X,p⟩,⟨D.fullIso a⟩⟩

theorem Equivalence.restrict_finite (e : F.Equivalence) (l : F.KLinear k) :
    (F.restrict (e.1.finite_iff l)).Equivalence :=
  e.restrict (e.1.finite_iff l) (fun a => a.finite_iff k)

end Cat.Functor

end HigherReconstruction.Periodic
