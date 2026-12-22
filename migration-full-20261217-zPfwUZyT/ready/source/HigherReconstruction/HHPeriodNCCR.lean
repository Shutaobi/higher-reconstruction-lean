import HigherReconstruction.HHPeriodPresentation
import HigherReconstruction.HHPeriodSummand
import HigherReconstruction.HHPeriodProposition

/-!
# Recovering the supported category, and the ambient one when generated

These are two distinct applications of the very same completed intrinsic
quotient. The first uses no NCCR hypothesis. The second uses generation
but does not need a support classification or dimension.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat.DG.Presentation
open HHPrimitive.COS
variable {O U O' U' I : Type v} {C V : Cat.{u} O} {D : Cat.{u} U}
  {C' : Cat.{u} O'} {D' : Cat.{u} U'} {K : Cat.{u} I}
  {f : O → U} {f' : O' → U'} {m : O → O'} {j : O → I}
  {Q : O} {Q' : O'} {q : Functor C V id} {ι : Functor V K j}
  {F : Functor C D f} {F' : Functor C' D' f'} {E : Functor C C' m}
variable {k : Type u} [Field k] [Enriched k C] [Enriched k V] [Enriched k K] [Enriched k D]
  {A : DG k C} {W : DG k V} {Z : DG k K} {L : DG k D}
variable [Enriched k C'] [Enriched k D'] {A' : DG k C'} {L' : DG k D'}

theorem full
    {R S R' S' : AlgebraDG k} {b : Booth R S} {b' : Booth R' S'} {M : U} {M' : U'}
    (a : Presentation b A L F Q M) (a' : Presentation b' A' L' F' Q' M')
    (u : PeriodUnit S (-2)) (u' : PeriodUnit S' (-2))
    (p : Roof A A' E) (eq : p.t.Quasi)
    (cones : C.Cones) (sh : C.Shifts) (tr : C'.Fill)
    (v : Quotient A W q C.Intrinsic) (r : SplitClosure W Z ι)
    (d : Descends A W q C.Intrinsic (L.full (D.thickOf (f Q))))
    (d' : Descends A W q C.Intrinsic (L'.full (D'.thickOf (f' Q'))))
    (l : ExtendsTo W Z ι (L.full (D.thickOf (f Q))))
    (l' : ExtendsTo W Z ι (L'.full (D'.thickOf (f' Q'))))
    (complete : D.Complete) (complete' : D'.Complete) (fill : D.Fill) (fill' : D'.Fill)
    (gen : D.Generator M) (gen' : D'.Generator M') :
    Nonempty (Path Z.world L.world) ∧ Nonempty (Path Z.world L'.world) ∧
    Nonempty (Path L.world L'.world) := by
  obtain ⟨⟨i⟩,⟨i'⟩⟩ := (a.action u).recover_thick (a'.action u') p eq cones sh tr v r
    d d' l l' complete complete' fill fill'
  let t := i.path.comp (L.exhaust (gen.replace a.iso))
  let t' := i'.path.comp (L'.exhaust (gen'.replace a'.iso))
  exact ⟨⟨t⟩,⟨t'⟩,⟨t.symm.comp t'⟩⟩

variable {R₁ R₂ : ℕ → Type u}
  [∀ n, CommRing (R₁ n)] [∀ n, CommRing (R₂ n)]
  [∀ n, Algebra k (R₁ n)] [∀ n, Algebra k (R₂ n)]
  [IsNoetherianRing (R₁ 0)] [IsLocalRing (R₁ 0)]
  [FiniteDimensional k ((R₁ 0) ⧸ IsLocalRing.maximalIdeal (R₁ 0))]
  [IsNoetherianRing (R₂ 0)] [IsLocalRing (R₂ 0)]
  [FiniteDimensional k ((R₂ 0) ⧸ IsLocalRing.maximalIdeal (R₂ 0))]
  {ρ : Rep k (R₁ 0) U} {ρ' : Rep k (R₂ 0) U'} {κ : U} {κ' : U'}
  {s t : Spine.Split}

theorem residue
    {R S R' S' : AlgebraDG k} {b : Booth R S} {b' : Booth R' S'} {M : U} {M' : U'}
    (a : Presentation b A L F Q M) (a' : Presentation b' A' L' F' Q' M')
    (u : PeriodUnit S (-2)) (u' : PeriodUnit S' (-2))
    (p : Roof A A' E) (eq : p.t.Quasi)
    (cones : C.Cones) (sh : C.Shifts) (tr : C'.Fill)
    (v : Quotient A W q C.Intrinsic) (r : SplitClosure W Z ι)
    (d : Descends A W q C.Intrinsic (L.full (D.thickOf (f Q))))
    (d' : Descends A W q C.Intrinsic (L'.full (D'.thickOf (f' Q'))))
    (l : ExtendsTo W Z ι (L.full (D.thickOf (f Q))))
    (l' : ExtendsTo W Z ι (L'.full (D'.thickOf (f' Q'))))
    (complete : D.Complete) (complete' : D'.Complete) (fill : D.Fill) (fill' : D'.Fill)
    (g : ρ.Geometry D κ) (g' : ρ'.Geometry D' κ')
    (non : ¬ Module.Free (R₁ 0) (ρ.T M)) (non' : ¬ Module.Free (R₂ 0) (ρ'.T M'))
    (h : SectionTwo R₁ R₂ s t L L' κ κ') :
    Nonempty (Path (L.full (D.thickOf κ)).world (L'.full (D'.thickOf κ')).world) ∧
    Spine.StableIso k R₁ R₂ s t ∧
    (s.dim = t.dim → Nonempty (R₁ 0 ≃ₐ[k] R₂ 0)) :=
  proposition_4_2 (a.action u) (a'.action u') p eq cones sh tr v r d d' l l' complete complete'
    fill fill' g g' (Rep.nonfree_iso g.order a.iso non) (Rep.nonfree_iso g'.order a'.iso non') h

end Cat.DG.Presentation

end HigherReconstruction.Periodic
