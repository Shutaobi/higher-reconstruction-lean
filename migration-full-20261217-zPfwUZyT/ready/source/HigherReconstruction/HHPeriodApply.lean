import HigherReconstruction.HHPeriodFree

/-!
# §4.1 and the first half of §4.2 on actual cohomology

For an arbitrary dg map we use only the ordinary comparison on the
free object, the eventual bijectivity on cohomology, and one negative
unit. The specialization to Booth also gives the explicit connective
quasi-isomorphism. All geometric identifications and the standard
perfect, Verdier, and idempotent-completion constructions remain visible.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide

variable {k : Type u} [Field k] {A L : AlgebraDG k}

open Cat
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  {X Y Z T Q : O} {q : Cat.Functor C V id} {F : Cat.Functor C D f} {G : Cat.Functor V D f}
variable {I : Type z} {K : Cat.{u} I} {j : O → I} {ι : Cat.Functor V K j}
  {g : I → U} {H : Cat.Functor K D g}

structure Scalars (xi : StrictDG A.W A.d L.W L.d) (Q : O) (F : Cat.Functor C D f) where
  src : Free A C Q
  tgt : Free L D (f Q)
  square (i : ℤ) (x : HHPrimitive.COS.H A i) :
    F.atDeg Q Q i (src.cohom i x) = tgt.cohom i (xi.onH i x)

variable {xi : StrictDG A.W A.d L.W L.d}

namespace Scalars
variable (p : Scalars (A:=A) (L:=L) xi Q F)
include p

theorem iff_on_free (i : ℤ) :
    Function.Bijective (F.atDeg Q Q i) ↔ Function.Bijective (xi.onH i) := by
  have e : ⇑(F.atDeg Q Q i) ∘ ⇑(p.src.cohom i) =
      ⇑(p.tgt.cohom i) ∘ ⇑(xi.onH i) := funext (p.square i)
  constructor
  · intro h
    have z := h.comp (p.src.cohom i).bijective
    rw [e] at z
    exact (Function.Bijective.of_comp_iff' (p.tgt.cohom i).bijective _).mp z
  · intro h
    have z := (p.tgt.cohom i).bijective.comp h
    rw [← e] at z
    constructor
    · intro x y eq
      obtain ⟨x,rfl⟩ := (p.src.cohom i).surjective x
      obtain ⟨y,rfl⟩ := (p.src.cohom i).surjective y
      exact congrArg (p.src.cohom i) (z.injective eq)
    · intro x
      obtain ⟨y,hy⟩ := z.surjective x
      exact ⟨p.src.cohom i y,hy⟩

theorem tail (neg : ∃ N : ℤ, ∀ i ≤ N, Function.Bijective (xi.onH i))
    {s : ℤ} (hs : s < 0) (u : PeriodUnit L s) : F.Tail Q := by
  obtain ⟨N,t⟩ := neg
  exact ⟨p.src.gen,p.tgt.gen,⟨N,fun i hi => (p.iff_on_free i).mpr (t i hi)⟩,
    ⟨s,hs,⟨p.tgt.period u⟩⟩⟩

theorem periodic_localization (neg : ∃ N : ℤ, ∀ i ≤ N, Function.Bijective (xi.onH i))
    {s : ℤ} (hs : s < 0) (u : PeriodUnit L s) (cones : C.Cones) (sh : C.Shifts)
    (v : RoofCalculus q C.Intrinsic) (d : Descent q C.Intrinsic D)
    (r : Completion ι) (l : Extension ι D) (complete : D.Complete) (fill : D.Fill) :
    (∀ X, C.Bounded Q X ↔ C.Intrinsic X) ∧
    (∀ X, C.Intrinsic X ↔ D.IsZero (f X)) ∧
    ∃ G : Cat.Functor V D f, Factors q F G ∧ G.FullyFaithful ∧
      ∃ (g : I → U) (H : Cat.Functor K D g), Nonempty (Extends ι G H) ∧ H.Equivalence :=
  (p.tail neg hs u).completed cones sh v d r l complete fill

end Scalars

namespace Booth
variable (b : Booth A L)
include b

theorem tail (p : Scalars (A:=A) (L:=L) b.xi Q F) (u : PeriodUnit L (-2)) :
    F.Tail Q :=
  p.tail ⟨0,b.comparison⟩ (by decide : (-2:ℤ) < 0) u

theorem recover (h : A.Nonpositive)
    (p : Scalars (A:=A) (L:=L) b.xi Q F) (u : PeriodUnit L (-2))
    (cones : C.Cones) (sh : C.Shifts)
    (v : RoofCalculus q C.Intrinsic) (d : Descent q C.Intrinsic D)
    (r : Completion ι) (l : Extension ι D) (complete : D.Complete) (fill : D.Fill) :
    (∃ e : Edge A L.tau, e.f.thenMap L.incl = b.xi) ∧
    (∀ X, C.Bounded Q X ↔ C.Intrinsic X) ∧
    (∀ X, C.Intrinsic X ↔ D.IsZero (f X)) ∧
    ∃ G : Cat.Functor V D f, Factors q F G ∧ G.FullyFaithful ∧
      ∃ (g : I → U) (H : Cat.Functor K D g), Nonempty (Extends ι G H) ∧ H.Equivalence :=
  ⟨⟨b.edge h,b.square h⟩,(b.tail p u).completed cones sh v d r l complete fill⟩

end Booth

end HigherReconstruction.Periodic
