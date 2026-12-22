import HigherReconstruction.HHPeriodKernel

/-!
# The structural Verdier inputs and inverting a homogeneous map

The generic quotient calculus consists of inversion of ordinary
denominators, existence of roofs and factorization of exact functors
killing the chosen subcategory. It does not give us a test for when a
roof vanishes, a cofinal family of denominators, or full faithfulness.
The source's objects are retained, as in the usual roof construction.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  {X Y Z T Q : O} {q : Functor C V id} {F : Functor C D f} {G : Functor V D f}

def Den (C : Cat.{u} O) (B : O → Prop) (s : C.Hom X Y) : Prop :=
  ∃ (T : O) (b : C.Hom Y T) (c : C.Hom T X), C.Triangle s b c ∧ B T

structure RoofCalculus (q : Functor C V id) (B : O → Prop) : Prop where
  invert {X Y : O} {s : C.Hom X Y} :
    C.Den B s → ∃ e : V.Iso X Y 0, e.hom = q.map s
  represent {X Y : O} {i : ℤ} {a : V.Hom X Y} : a ∈ V.W X Y i →
    ∃ (Z : O) (s : C.Hom Z X) (b : C.Hom Z Y),
      C.Den B s ∧ b ∈ C.W Z Y i ∧ V.mul (q.map s) a = q.map b

def Factors (q : Functor C V id) (F : Functor C D f) (G : Functor V D f) : Prop :=
  ∀ {A B : O} (x : C.Hom A B), G.map (q.map x) = F.map x

/-- The existence part of the ordinary universal property, for the
particular target D, in the model with the same set of objects. -/
def Descent (q : Functor C V id) (B : O → Prop) (D : Cat.{u} U) : Prop :=
  ∀ {f : O → U} (F : Functor C D f), (∀ X, B X → D.IsZero (f X)) →
    ∃ G : Functor V D f, Factors q F G

namespace Functor.Tail
variable (h : F.Tail Q)
include h

theorem factor (d : Descent q (C.Bounded Q) D) : ∃ G : Functor V D f, Factors q F G :=
  d F (fun X => (h.kernel X).mp)

/-- Shift the domain to degree zero and use the distinguished triangle of
the resulting ordinary arrow. A cone whose image is zero is bounded by
the kernel computation. -/
theorem denominator (cones : C.Cones) {s : C.Hom X Y} (hs : s ∈ C.W X Y 0)
    (u : D.Iso (f X) (f Y) 0) (e : u.hom = F.map s) : C.Den (C.Bounded Q) s := by
  obtain ⟨T,b,c,t⟩ := cones s hs
  exact ⟨T,b,c,t,(h.kernel T).mpr ((F.tri t).cone_zero u e)⟩

theorem invert_homogeneous (v : RoofCalculus q (C.Bounded Q))
    (cones : C.Cones) (sh : C.Shifts) {a : C.Hom X Y} {i : ℤ}
    (ha : a ∈ C.W X Y i) (u : D.Iso (f X) (f Y) i) (e : u.hom = F.map a) :
    ∃ z : V.Iso X Y i, z.hom = q.map a := by
  obtain ⟨T,⟨p⟩⟩ := sh X (-i)
  have t : C.mul p.hom a ∈ C.W T Y 0 := C.mul_mem' p.grade ha (by omega)
  let w := (F.iso p).comp u (show -i+i=0 by omega)
  have d := h.denominator cones t w (by
    change D.mul (F.map p.hom) u.hom = _
    rw [F.mul,e])
  obtain ⟨z,hz⟩ := v.invert d
  refine ⟨(q.iso p).symm.comp z (by omega), ?_⟩
  change V.mul (q.map p.inv) z.hom = q.map a
  rw [hz,q.mul,← V.assoc,← q.mul,p.right,q.one,V.one_mul]

end Functor.Tail
end Cat

end HigherReconstruction.Periodic
