import HigherReconstruction.HHPeriodDGDescent
import HigherReconstruction.HHPeriodPair

/-!
# §4.2: a common enhanced quotient and actual dg equivalences

The input Morita comparison is represented on the enhanced perfect
categories by a roof with both strict legs quasi-equivalences. The two
extension-of-scalars arrows are strict dg models. On output we obtain
two spans from the same dg category, also after taking the full dg
subcategories cut out by finite-dimensional H⁰ of the Hom complexes.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  {X Y Z T Q : O} {q : Functor C V id} {F : Functor C D f} {G : Functor V D f}
variable {I : Type z} {K : Cat.{u} I} {j : O → I} {ι : Functor V K j}
  {g : I → U} {H : Functor K D g}
universe v' w'
variable {O' : Type v'} {U' : Type w'} {C' : Cat.{u} O'} {D' : Cat.{u} U'}
  {m : O → O'} {E : Functor C C' m} {f' : O' → U'} {F' : Functor C' D' f'} {Q' : O'}
variable {k : Type u} [Field k] [Enriched k C] [Enriched k V] [Enriched k K] [Enriched k D]
  {A : DG k C} {W : DG k V} {Z : DG k K} {L : DG k D}
variable [Enriched k C'] [Enriched k D'] {A' : DG k C'} {L' : DG k D'}

namespace DG

theorem common (t : F.Tail Q) (t' : F'.Tail Q')
    (a : Strict A L F) (a' : Strict A' L' F') (p : Roof A A' E) (eq : p.t.Quasi)
    (cones : C.Cones) (sh : C.Shifts) (tr : C'.Fill)
    (v : Quotient A W q C.Intrinsic) (r : SplitClosure W Z ι)
    (d : Descends A W q C.Intrinsic L) (d' : Descends A W q C.Intrinsic L')
    (l : ExtendsTo W Z ι L) (l' : ExtendsTo W Z ι L')
    (complete : D.Complete) (complete' : D'.Complete) (fill : D.Fill) (fill' : D'.Fill) :
    Nonempty (Comparison q ι F W Z L) ∧ Nonempty (Comparison q ι (E.follow F') W Z L') := by
  obtain ⟨X,_,h⟩ := t'.transport (p.quasi_iff.mp eq) cones tr
  exact ⟨recover t a.roof cones sh v r d l complete fill,
    recover h (p.follow a') cones sh v r d' l' complete' fill'⟩

open HHPrimitive.COS

/-- No assumption of a period-preserving comparison or an equivalence
between the two periodic targets. Booth and hypersurface periodicity
enter separately on the two sides. -/
theorem booth_pair {R S R' S' : AlgebraDG k}
    (b : Booth R S) (b' : Booth R' S')
    (s : Scalars (A:=R) (L:=S) b.xi Q F) (s' : Scalars (A:=R') (L:=S') b'.xi Q' F')
    (u : PeriodUnit S (-2)) (u' : PeriodUnit S' (-2))
    (a : Strict A L F) (a' : Strict A' L' F') (p : Roof A A' E) (eq : p.t.Quasi)
    (cones : C.Cones) (sh : C.Shifts) (tr : C'.Fill)
    (v : Quotient A W q C.Intrinsic) (r : SplitClosure W Z ι)
    (d : Descends A W q C.Intrinsic L) (d' : Descends A W q C.Intrinsic L')
    (l : ExtendsTo W Z ι L) (l' : ExtendsTo W Z ι L')
    (complete : D.Complete) (complete' : D'.Complete) (fill : D.Fill) (fill' : D'.Fill) :
    (Nonempty (Span Z L) ∧ Nonempty (Span Z L')) ∧
    (Nonempty (Span (Z.full (K.FiniteEnd k)) (L.full (D.FiniteEnd k))) ∧
      Nonempty (Span (Z.full (K.FiniteEnd k)) (L'.full (D'.FiniteEnd k)))) := by
  obtain ⟨⟨x⟩,⟨y⟩⟩ := common (b.tail s u) (b'.tail s' u') a a' p eq cones sh tr v r d d' l l'
    complete complete' fill fill'
  exact ⟨⟨⟨x.span⟩,⟨y.span⟩⟩,⟨⟨x.support⟩,⟨y.support⟩⟩⟩

end DG
end Cat

end HigherReconstruction.Periodic
