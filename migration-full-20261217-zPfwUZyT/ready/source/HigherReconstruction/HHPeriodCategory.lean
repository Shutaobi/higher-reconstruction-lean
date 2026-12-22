import HigherReconstruction.HHPeriodFive

/-!
# Homogeneous morphisms, composition and invertibility

Use the graded additive category H* of the enhancement, not only H⁰.
The convention is W(X,Y,i) = Hom(X,Y[i]); 'mul a b' first applies a.
Dist selects the actual distinguished triangles, not all exact diagrams.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

structure Cat (O : Type v) where
  Hom : O → O → Type u
  [add (X Y : O) : AddCommGroup (Hom X Y)]
  W (X Y : O) : ℤ → AddSubgroup (Hom X Y)
  one (X : O) : Hom X X
  mul {X Y Z : O} : Hom X Y → Hom Y Z → Hom X Z
  one_mul {X Y : O} (a : Hom X Y) : mul (one X) a = a
  mul_one {X Y : O} (a : Hom X Y) : mul a (one Y) = a
  assoc {X Y Z T : O} (a : Hom X Y) (b : Hom Y Z) (c : Hom Z T) :
    mul (mul a b) c = mul a (mul b c)
  add_mul {X Y Z : O} (a a' : Hom X Y) (b : Hom Y Z) :
    mul (a+a') b = mul a b + mul a' b
  mul_add {X Y Z : O} (a : Hom X Y) (b b' : Hom Y Z) :
    mul a (b+b') = mul a b + mul a b'
  one_mem (X : O) : one X ∈ W X X 0
  mul_mem {X Y Z : O} {i j : ℤ} {a : Hom X Y} {b : Hom Y Z} :
    a ∈ W X Y i → b ∈ W Y Z j → mul a b ∈ W X Z (i+j)
  Dist {X Y Z : O} : Hom X Y → Hom Y Z → Hom Z X → Prop

attribute [instance] Cat.add

namespace Cat

variable {O : Type v} (C : Cat.{u} O) {X Y Z T : O}

theorem zero_mul (a : C.Hom Y Z) : C.mul (0 : C.Hom X Y) a = 0 := by
  have h := C.add_mul (0 : C.Hom X Y) 0 a
  rw [zero_add] at h
  exact add_left_cancel ((add_zero _).trans h).symm

theorem mul_zero (a : C.Hom X Y) : C.mul a (0 : C.Hom Y Z) = 0 := by
  have h := C.mul_add a (0 : C.Hom Y Z) 0
  rw [zero_add] at h
  exact add_left_cancel ((add_zero _).trans h).symm

theorem mul_mem' {a : C.Hom X Y} {b : C.Hom Y Z} {i j l : ℤ}
    (ha : a ∈ C.W X Y i) (hb : b ∈ C.W Y Z j) (e : i+j=l) :
    C.mul a b ∈ C.W X Z l := e ▸ C.mul_mem ha hb

def pre {a : C.Hom X Y} {s : ℤ} (ha : a ∈ C.W X Y s)
    (Z : O) (i j : ℤ) (e : s+i=j) : C.W Y Z i →+ C.W X Z j where
  toFun b := ⟨C.mul a b.val,C.mul_mem' ha b.property e⟩
  map_zero' := Subtype.ext (C.mul_zero a)
  map_add' _ _ := Subtype.ext (C.mul_add _ _ _)

def post {b : C.Hom Y Z} {s : ℤ} (hb : b ∈ C.W Y Z s)
    (X : O) (i j : ℤ) (e : i+s=j) : C.W X Y i →+ C.W X Z j where
  toFun a := ⟨C.mul a.val b,C.mul_mem' a.property hb e⟩
  map_zero' := Subtype.ext (C.zero_mul b)
  map_add' _ _ := Subtype.ext (C.add_mul _ _ _)

def IsZero (X : O) : Prop := C.one X = 0

theorem to_zero (h : C.IsZero Y) (a : C.Hom X Y) : a = 0 := by
  rw [← C.mul_one a, show C.one Y = 0 from h, C.mul_zero]

theorem from_zero (h : C.IsZero X) (a : C.Hom X Y) : a = 0 := by
  rw [← C.one_mul a, show C.one X = 0 from h, C.zero_mul]

structure Iso (X Y : O) (i : ℤ) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  grade : hom ∈ C.W X Y i
  cog : inv ∈ C.W Y X (-i)
  left : C.mul hom inv = C.one X
  right : C.mul inv hom = C.one Y

namespace Iso
variable {C} {i j : ℤ}

def refl (C : Cat.{u} O) (X : O) : C.Iso X X 0 :=
  ⟨C.one X,C.one X,C.one_mem X,by rw [show -(0:ℤ)=0 by omega]; exact C.one_mem X,
    C.one_mul _,C.one_mul _⟩

def comp (a : C.Iso X Y i) (b : C.Iso Y Z j) {l : ℤ} (h : i+j=l) :
    C.Iso X Z l where
  hom := C.mul a.hom b.hom
  inv := C.mul b.inv a.inv
  grade := C.mul_mem' a.grade b.grade h
  cog := C.mul_mem' b.cog a.cog (by omega)
  left := by rw [C.assoc,← C.assoc b.hom,b.left,C.one_mul,a.left]
  right := by rw [C.assoc,← C.assoc a.inv,a.right,C.one_mul,b.right]

def symm (a : C.Iso X Y i) : C.Iso Y X (-i) :=
  ⟨a.inv,a.hom,a.cog,by rw [show - -i = i by omega]; exact a.grade,a.right,a.left⟩

theorem cancel (a : C.Iso X Y i) {f g : C.Hom Y Z}
    (h : C.mul a.hom f = C.mul a.hom g) : f = g := by
  have t := congrArg (C.mul a.inv) h
  simpa only [← C.assoc,a.right,C.one_mul] using t

theorem cancel_zero (a : C.Iso X Y i) {f : C.Hom Y Z}
    (h : C.mul a.hom f = 0) : f = 0 :=
  a.cancel (h.trans (C.mul_zero _).symm)

theorem post_zero (a : C.Iso X Y i) {f : C.Hom T X}
    (h : C.mul f a.hom = 0) : f = 0 := by
  rw [← C.mul_one f, ← a.left, ← C.assoc, h, C.zero_mul]

end Iso
end Cat

end HigherReconstruction.Periodic
