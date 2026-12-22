import HigherReconstruction.HHPeriodRealized

/-!
# Proposition 4.2 with the precisely instantiated support cut

The still separate §2 inputs below are those used for the comparison
over the complex field, the transfer of contact jets and Knörrer. They
contain no periodic-localization or support-restriction fields. Both
the ambient and the supported equivalences are zigzags of actual dg
quasi-equivalences, and the representatives use the zeroth rings of
the two stabilization families.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
namespace DG
open Spine
variable {O U O' U' I : Type v} {C V : Cat.{u} O} {D : Cat.{u} U}
  {C' : Cat.{u} O'} {D' : Cat.{u} U'} {K : Cat.{u} I}
  {f : O → U} {f' : O' → U'} {m : O → O'} {j : O → I}
  {Q : O} {Q' : O'} {q : Functor C V id} {ι : Functor V K j}
  {F : Functor C D f} {F' : Functor C' D' f'} {E : Functor C C' m}
variable {k : Type u} [Field k] [Enriched k C] [Enriched k V] [Enriched k K] [Enriched k D]
  {A : DG k C} {W : DG k V} {Z : DG k K} {L : DG k D}
variable [Enriched k C'] [Enriched k D'] {A' : DG k C'} {L' : DG k D'}

variable {R₁ R₂ : ℕ → Type u}
  [∀ n, CommRing (R₁ n)] [∀ n, CommRing (R₂ n)]
  [∀ n, Algebra k (R₁ n)] [∀ n, Algebra k (R₂ n)]
  [IsNoetherianRing (R₁ 0)] [IsLocalRing (R₁ 0)]
  [FiniteDimensional k ((R₁ 0) ⧸ IsLocalRing.maximalIdeal (R₁ 0))]
  [IsNoetherianRing (R₂ 0)] [IsLocalRing (R₂ 0)]
  [FiniteDimensional k ((R₂ 0) ⧸ IsLocalRing.maximalIdeal (R₂ 0))]
  {ρ : Rep k (R₁ 0) U} {ρ' : Rep k (R₂ 0) U'} {κ : U} {κ' : U'}
  {s t : Spine.Split}

structure SectionTwo (R₁ R₂ : ℕ → Type u)
    [∀ n, CommRing (R₁ n)] [∀ n, CommRing (R₂ n)]
    [∀ n, Algebra k (R₁ n)] [∀ n, Algebra k (R₂ n)]
    (s t : Split) (L : DG k D) (L' : DG k D') (κ : U) (κ' : U') where
  ComplexSupport : Type*
  ComplexCorner : Type*
  ComplexContact : Type*
  Contact : Type*
  reduce : Path (L.full (D.thickOf κ)).world (L'.full (D'.thickOf κ')).world → Nonempty ComplexSupport
  primitive : ComplexSupport → Nonempty ComplexCorner
  recover : ComplexCorner → s.residual = t.residual ∧
    s.rank % 2 = t.rank % 2 ∧ Nonempty ComplexContact
  contactJets : ComplexContact → JetData Contact
  matchForms : ∀ a b, s.residual = t.residual → s.rank + 2 * a = t.rank + 2 * b →
    Contact → Nonempty (R₁ a ≃ₐ[k] R₂ b)
  periodic : ∀ a b, (R₁ a ≃ₐ[k] R₂ b) → Nonempty (Path L.world L'.world)

def SectionTwo.classify (h : SectionTwo R₁ R₂ s t L L' κ κ')
    (g : ρ.Geometry D κ) (g' : ρ'.Geometry D' κ') :
    Classification k R₁ R₂ s t (Path (L.full (D.thickOf κ)).world (L'.full (D'.thickOf κ')).world)
      (Path L.world L'.world) where
  ComplexSupport := h.ComplexSupport
  ComplexCorner := h.ComplexCorner
  ComplexContact := h.ComplexContact
  Contact := h.Contact
  reduce := h.reduce
  primitive := h.primitive
  recover := h.recover
  contactJets := h.contactJets
  matchForms := h.matchForms
  periodic := h.periodic
  cut := g.supportCut g' L L'

theorem proposition_4_2
    (x : Action A L F Q) (x' : Action A' L' F' Q') (p : Roof A A' E) (eq : p.t.Quasi)
    (cones : C.Cones) (sh : C.Shifts) (tr : C'.Fill)
    (v : Quotient A W q C.Intrinsic) (r : SplitClosure W Z ι)
    (d : Descends A W q C.Intrinsic (L.full (D.thickOf (f Q))))
    (d' : Descends A W q C.Intrinsic (L'.full (D'.thickOf (f' Q'))))
    (l : ExtendsTo W Z ι (L.full (D.thickOf (f Q))))
    (l' : ExtendsTo W Z ι (L'.full (D'.thickOf (f' Q'))))
    (complete : D.Complete) (complete' : D'.Complete) (fill : D.Fill) (fill' : D'.Fill)
    (g : ρ.Geometry D κ) (g' : ρ'.Geometry D' κ')
    (non : ¬ Module.Free (R₁ 0) (ρ.T (f Q))) (non' : ¬ Module.Free (R₂ 0) (ρ'.T (f' Q')))
    (h : SectionTwo R₁ R₂ s t L L' κ κ') :
    Nonempty (Path (L.full (D.thickOf κ)).world (L'.full (D'.thickOf κ')).world) ∧
    StableIso k R₁ R₂ s t ∧
    (s.dim = t.dim → Nonempty (R₁ 0 ≃ₐ[k] R₂ 0)) := by
  obtain ⟨_,_,a⟩ := x.closed_point x' p eq cones sh tr v r d d' l l' complete complete' fill fill'
    g g' non non'
  let c := h.classify g g'
  obtain ⟨h₁,h₂,_⟩ := theorem_2_1 c
  exact ⟨a,h₂.mp (h₁.mp a),fun dim => fixed_dimension c dim a⟩

end DG
end Cat

end HigherReconstruction.Periodic
