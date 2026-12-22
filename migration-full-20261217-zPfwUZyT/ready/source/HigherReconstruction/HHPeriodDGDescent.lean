import HigherReconstruction.HHPeriodDGCompose

/-!
# Enhanced universal properties used by §4.1

The external dg inputs are existence parts of two generic universal
properties. They apply to an arbitrary represented quasi-functor killing
the specified subcategory, respectively to an arbitrary represented
quasi-functor with an idempotent-complete target. They give only
representatives and comparison squares. In particular they do not
assert that either output is quasi-fully faithful or a quasi-equivalence.

The Verdier quotient has unchanged objects; as in the ordinary
factorization above the descended H* model is taken with the same
object map, by transport along the comparison isomorphisms.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  {X Y Z T Q : O} {q : Functor C V id} {F : Functor C D f} {G : Functor V D f}
variable {I : Type z} {K : Cat.{u} I} {j : O → I} {ι : Functor V K j}
  {g : I → U} {H : Functor K D g}
variable {k : Type u} [Field k] [Enriched k C] [Enriched k V] [Enriched k K] [Enriched k D]
  {A : DG k C} {W : DG k V} {Z : DG k K} {L : DG k D}

namespace DG

structure Quotient (A : DG k C) (W : DG k V) (q : Functor C V id) (P : O → Prop) where
  arrow : Strict A W q
  roofs : RoofCalculus q P
  kill : ∀ X, P X → V.IsZero X

structure SplitClosure (W : DG k V) (Z : DG k K) (ι : Functor V K j) where
  arrow : Strict W Z ι
  closure : Completion ι

def Descends (A : DG k C) (W : DG k V) (q : Functor C V id) (P : O → Prop) (L : DG k D) : Prop :=
  ∀ {f : O → U} {F : Functor C D f}, Roof A L F → (∀ X, P X → D.IsZero (f X)) →
    ∃ G : Functor V D f, Factors q F G ∧ Nonempty (Roof W L G)

def ExtendsTo (W : DG k V) (Z : DG k K) (ι : Functor V K j) (L : DG k D) : Prop :=
  D.Complete → ∀ {f : O → U} {G : Functor V D f}, Roof W L G →
    ∃ (g : I → U) (H : Functor K D g), Nonempty (Extends ι G H) ∧ Nonempty (Roof Z L H)

structure Comparison (q : Functor C V id) (ι : Functor V K j) (F : Functor C D f)
    (W : DG k V) (Z : DG k K) (L : DG k D) where
  graded : Recovery q ι F
  part : Roof W L graded.descended
  total : Roof Z L graded.completed

def Comparison.span (x : Comparison q ι F W Z L) : Span Z L :=
  x.total.span x.graded.equiv

def Comparison.support (x : Comparison q ι F W Z L) :
    Span (Z.full (K.FiniteEnd k)) (L.full (D.FiniteEnd k)) := x.span.finite

/-- Recover the actual dg equivalence span, not just a map at the level
of cohomology. All nonstructural inputs are the negative comparison and
the period on the free object contained in 'Tail'. -/
theorem recover (t : F.Tail Q) (a : Roof A L F) (cones : C.Cones) (sh : C.Shifts)
    (v : Quotient A W q C.Intrinsic) (r : SplitClosure W Z ι)
    (d : Descends A W q C.Intrinsic L) (l : ExtendsTo W Z ι L)
    (complete : D.Complete) (fill : D.Fill) :
    Nonempty (Comparison q ι F W Z L) := by
  obtain ⟨G,s,⟨b⟩⟩ := d a (fun X => (t.intrinsic_kernel X).mp)
  obtain ⟨g,H,⟨e⟩,⟨p⟩⟩ := l complete b
  have h := v.roofs
  rw [← (show C.Bounded Q = C.Intrinsic from
    funext fun X => propext (C.bounded_iff t.source X))] at h
  have ff : G.FullyFaithful := t.quotient_ff h cones sh s
  have eq : H.Equivalence := e.equivalence r.closure q t.source t.target ff fill
  exact ⟨⟨⟨G,s,ff,g,H,e,eq⟩,b,p⟩⟩

end DG
end Cat

end HigherReconstruction.Periodic
