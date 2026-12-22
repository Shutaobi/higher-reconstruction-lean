import HigherReconstruction.HHPeriodCompletion

/-!
# §4.1: the canonical presentation up to perfect equivalence

The graded-Hom criterion for the equivalence is stated explicitly: all
degreewise Hom bijections and a degree-zero isomorphism to an image for
every target object. A separate lemma transports the defining vanishing
test of the subcategory under any perfect equivalence.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  {X Y Z T Q : O} {q : Functor C V id} {F : Functor C D f} {G : Functor V D f}
variable {I : Type z} {K : Cat.{u} I} {j : O → I} {ι : Functor V K j}
  {g : I → U} {H : Functor K D g}

namespace Functor

def Equivalence (F : Functor C D f) : Prop :=
  F.FullyFaithful ∧ ∀ Y, InImage D f Y

theorem FullyFaithful.bounded_iff (ff : F.FullyFaithful) (X Y : O) :
    C.Bounded X Y ↔ D.Bounded (f X) (f Y) := by
  constructor
  · rintro ⟨N,t⟩
    refine ⟨N,fun i hi a ha => ?_⟩
    obtain ⟨b,hb,rfl⟩ := F.full_at (ff X Y i).surjective ha
    rw [t i hi b hb,map_zero]
  · rintro ⟨N,t⟩
    exact ⟨N,fun i hi a ha => F.faithful_at (ff X Y i).injective ha (t i hi _ (F.grade ha))⟩

theorem Equivalence.intrinsic_iff (e : F.Equivalence) (X : O) :
    C.Intrinsic X ↔ D.Intrinsic (f X) := by
  constructor
  · intro h Y
    obtain ⟨Z,⟨u⟩⟩ := e.2 Y
    have t := (e.1.bounded_iff Z X).mp (h Z)
    exact (D.bounded_source (f X)).split u.symm.grade u.symm.cog u.symm.left t
  · exact fun h Z => (e.1.bounded_iff Z X).mpr (h (f Z))

/-- Applied to the graded Hom categories of the enhanced perfect
categories, the final equivalence is via the exact extension of the
functor induced on the dg quotient. The existence principles for
quotients and completion are generic, not statements about periodicity. -/
theorem Tail.completed (h : F.Tail Q) (cones : C.Cones) (sh : C.Shifts)
    (v : RoofCalculus q C.Intrinsic) (d : Descent q C.Intrinsic D)
    (k : Completion ι) (l : Extension ι D) (complete : D.Complete) (fill : D.Fill) :
    (∀ X, C.Bounded Q X ↔ C.Intrinsic X) ∧
    (∀ X, C.Intrinsic X ↔ D.IsZero (f X)) ∧
    ∃ G : Functor V D f, Factors q F G ∧ G.FullyFaithful ∧
      ∃ (g : I → U) (H : Functor K D g), Nonempty (Extends ι G H) ∧ H.Equivalence := by
  obtain ⟨G,r,ff,_⟩ := h.intrinsic_localization cones sh v d
  obtain ⟨g,H,⟨e⟩⟩ := l complete G
  exact ⟨C.bounded_iff h.source,h.intrinsic_kernel,G,r,ff,g,H,⟨e⟩,
    e.equivalence k q h.source h.target ff fill⟩

end Functor
end Cat

end HigherReconstruction.Periodic
