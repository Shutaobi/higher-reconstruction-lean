import HigherReconstruction.HHPeriodRoofs

/-!
# §4.1: quotient comparison before idempotent completion

'FullyFaithful' is on every cohomology group of every Hom complex.
'Dense' denotes thick generation, not essential surjectivity of the
uncompleted quotient. The kernel makes no reference to a period.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  {X Y Z T Q : O} {q : Functor C V id} {F : Functor C D f} {G : Functor V D f}

namespace Functor

def FullyFaithful (F : Functor C D f) : Prop :=
  ∀ (X Y : O) (i : ℤ), Function.Bijective (F.atDeg X Y i)

def Dense (D : Cat.{u} U) (f : O → U) : Prop :=
  ∀ P : U → Prop, D.Thick P → (∀ X, P (f X)) → ∀ Y, P Y

theorem dense_of_gen (gen : D.Generator (f Q)) : Dense D f :=
  fun P t h => gen P t (h Q)

theorem Tail.localization (h : F.Tail Q) (cones : C.Cones) (sh : C.Shifts)
    (v : RoofCalculus q (C.Bounded Q)) (d : Descent q (C.Bounded Q) D) :
    (∀ X, C.Bounded Q X ↔ C.Intrinsic X) ∧
    (∀ X, C.Intrinsic X ↔ D.IsZero (f X)) ∧
    ∃ G : Functor V D f, Factors q F G ∧ G.FullyFaithful ∧ Dense D f := by
  obtain ⟨G,r⟩ := h.factor d
  exact ⟨C.bounded_iff h.source,h.intrinsic_kernel,G,r,h.quotient_ff v cones sh r,
    dense_of_gen h.target⟩

/-- A quotient built from the intrinsic criterion, with no dependence
on a chosen generator or period in the definition of the denominators. -/
theorem Tail.intrinsic_localization (h : F.Tail Q) (cones : C.Cones) (sh : C.Shifts)
    (v : RoofCalculus q C.Intrinsic) (d : Descent q C.Intrinsic D) :
    ∃ G : Functor V D f, Factors q F G ∧ G.FullyFaithful ∧ Dense D f := by
  have e : C.Bounded Q = C.Intrinsic := funext fun X => propext (C.bounded_iff h.source X)
  rw [← e] at v d
  exact (h.localization cones sh v d).2.2

end Functor
end Cat

end HigherReconstruction.Periodic
