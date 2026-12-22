import HigherReconstruction.HHPeriodYoneda
import HigherReconstruction.HHPeriodImagePath

/-!
# §4.2: passage from actual endomorphism comparisons to the residue categories

An action consists of the enhanced functor taking the perfect generator
to the geometric object, the comparison on that one Hom complex, and
the hypersurface period. Both targets start as the ambient categories.
We form their full subcategories on thick(M), restrict each comparison,
and recover both from the same completed quotient. No assertion that
per(L_M) or either ambient category has already been recovered is an input.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
namespace DG
open HHPrimitive.COS
variable {O U O' U' I : Type v} {C V : Cat.{u} O} {D : Cat.{u} U}
  {C' : Cat.{u} O'} {D' : Cat.{u} U'} {K : Cat.{u} I}
  {f : O → U} {f' : O' → U'} {m : O → O'} {j : O → I}
  {Q : O} {Q' : O'} {q : Functor C V id} {ι : Functor V K j}
  {F : Functor C D f} {F' : Functor C' D' f'} {E : Functor C C' m}
variable {k : Type u} [Field k] [Enriched k C] [Enriched k V] [Enriched k K] [Enriched k D]
  {A : DG k C} {W : DG k V} {Z : DG k K} {L : DG k D}
variable [Enriched k C'] [Enriched k D'] {A' : DG k C'} {L' : DG k D'}

structure Action (A : DG k C) (L : DG k D) (F : Functor C D f) (Q : O) where
  generator : C.Generator Q
  arrow : Strict A L F
  booth : ∀ i : ℤ, i ≤ 0 → Function.Bijective (arrow.actual.onH Q Q i)
  period : PeriodUnit (L.endDG (f Q)) (-2)

namespace Action

theorem connective (x : Action A L F Q) (h : (A.endDG Q).Nonpositive) :
    ∃ e : Edge (A.endDG Q) (L.endDG (f Q)).tau,
      e.f.thenMap (L.endDG (f Q)).incl = x.arrow.endMap Q :=
  ⟨(x.arrow.booth x.booth).edge h,(x.arrow.booth x.booth).square h⟩

theorem recover_thick
    (x : Action A L F Q) (x' : Action A' L' F' Q') (p : Roof A A' E) (eq : p.t.Quasi)
    (cones : C.Cones) (sh : C.Shifts) (tr : C'.Fill)
    (v : Quotient A W q C.Intrinsic) (r : SplitClosure W Z ι)
    (d : Descends A W q C.Intrinsic (L.full (D.thickOf (f Q))))
    (d' : Descends A W q C.Intrinsic (L'.full (D'.thickOf (f' Q'))))
    (l : ExtendsTo W Z ι (L.full (D.thickOf (f Q))))
    (l' : ExtendsTo W Z ι (L'.full (D'.thickOf (f' Q'))))
    (complete : D.Complete) (complete' : D'.Complete) (fill : D.Fill) (fill' : D'.Fill) :
    Nonempty (Span Z (L.full (D.thickOf (f Q)))) ∧
      Nonempty (Span Z (L'.full (D'.thickOf (f' Q')))) := by
  obtain ⟨⟨s⟩,⟨t⟩⟩ := common
    (x.arrow.recovers x.generator x.booth x.period)
    (x'.arrow.recovers x'.generator x'.booth x'.period)
    (x.arrow.toThick x.generator) (x'.arrow.toThick x'.generator)
    p eq cones sh tr v r d d' l l'
    ((D.thickOf_thick _).complete complete) ((D'.thickOf_thick _).complete complete')
    (full_fill _ fill) (full_fill _ fill')
  exact ⟨⟨s.span⟩,⟨t.span⟩⟩

variable {R R' : Type u} [CommRing R] [Algebra k R] [IsNoetherianRing R] [IsLocalRing R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
  [CommRing R'] [Algebra k R'] [IsNoetherianRing R'] [IsLocalRing R']
  [FiniteDimensional k (R' ⧸ IsLocalRing.maximalIdeal R')]
  {ρ : Rep k R U} {ρ' : Rep k R' U'} {κ : U} {κ' : U'}

theorem closed_point
    (x : Action A L F Q) (x' : Action A' L' F' Q') (p : Roof A A' E) (eq : p.t.Quasi)
    (cones : C.Cones) (sh : C.Shifts) (tr : C'.Fill)
    (v : Quotient A W q C.Intrinsic) (r : SplitClosure W Z ι)
    (d : Descends A W q C.Intrinsic (L.full (D.thickOf (f Q))))
    (d' : Descends A W q C.Intrinsic (L'.full (D'.thickOf (f' Q'))))
    (l : ExtendsTo W Z ι (L.full (D.thickOf (f Q))))
    (l' : ExtendsTo W Z ι (L'.full (D'.thickOf (f' Q'))))
    (complete : D.Complete) (complete' : D'.Complete) (fill : D.Fill) (fill' : D'.Fill)
    (g : ρ.Geometry D κ) (g' : ρ'.Geometry D' κ')
    (non : ¬ Module.Free R (ρ.T (f Q))) (non' : ¬ Module.Free R' (ρ'.T (f' Q'))) :
    Nonempty (Path Z.world.finite (L.full (D.thickOf κ)).world) ∧
    Nonempty (Path Z.world.finite (L'.full (D'.thickOf κ')).world) ∧
    Nonempty (Path (L.full (D.thickOf κ)).world (L'.full (D'.thickOf κ')).world) := by
  obtain ⟨⟨a⟩,⟨b⟩⟩ := x.recover_thick x' p eq cones sh tr v r d d' l l' complete complete' fill fill'
  let left := a.path.finite.comp (g.nested L non)
  let right := b.path.finite.comp (g'.nested L' non')
  exact ⟨⟨left⟩,⟨right⟩,⟨left.symm.comp right⟩⟩

end Action
end DG
end Cat

end HigherReconstruction.Periodic
