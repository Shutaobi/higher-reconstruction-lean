import HigherReconstruction.KDLabel
import HigherReconstruction.KDOriginal

/-! The named dg extension on Q, the canonical H⁰ mark and the actual presentation at ΓM. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.ExactImage
open Periodic Periodic.Cat Periodic.Cat.DG Standard HHPrimitive.COS
attribute [local instance] Cat.finite_prod
universe u v
set_option maxHeartbeats 1250000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 120000
variable {k T M : Type u} [Field k] [CommRing T]
  [AddCommGroup M] [Module T M] [Module.Finite T M]
  {O : Type v} {D : Cat.{u} O}
  {Γ : ∀ (U : Type u) [AddCommGroup U] [Module T U] [Module.Finite T U], O}
  (F : ExactImage T D Γ) (free : D.IsZero (Γ T))

open PeifferBar.Adjoined
variable {V : Type u} [AddCommGroup V] [Module T V] [Module.Finite T V]
  [Enriched k D] [Algebra k T] [Module k M] [IsScalarTower k T M]
  {P : Type v} {C₀ : Cat.{u} P} [Enriched k C₀]
  {f : P → O} {G₀ : Cat.Functor C₀ D f} {Q : P} {A : DG k C₀} {B : DG k D}
  (e : V ≃ₗ[T] (T × M)) (s : D.Iso (f Q) (Γ V) 0)
  (p : Strict A B G₀)
  (src : Edge (full ((C T M).data k)) (A.endDG Q))
  (gen : C₀.Generator Q) (cmp : p.Comparison src)
local notation "W₀" => Corner.data (C T M) k

def marked : Presentation (p.literal src cmp) A B G₀ Q (Γ M) :=
  p.originalAt src gen cmp (F.forgetColumn free e s)

theorem marked_arrow : (F.marked free e s p src gen cmp).arrow = p := rfl

theorem marked_all (j : ℤ) (x : H (B.endDG (f Q)) j) :
    B.cohom (Γ M) (Γ M) j ((F.marked free e s p src gen cmp).target.equiv j x) =
      (F.forgetColumn free e s).transport j (B.cohom (f Q) (f Q) j x) :=
  p.originalAt_target src gen cmp _ j x

theorem marked_class (h : F.Coefficients B e s (p.literal src cmp))
    (x : H (full W₀) 0) :
    B.cohom (Γ M) (Γ M) 0 ((F.marked free e s p src gen cmp).target.equiv 0
      ((p.literal src cmp).xi.onH 0 x)) =
        F.stableClass ((actual k).symm (fullH0 W₀ x)) :=
  (F.marked_all free e s p src gen cmp _ _).trans
    (F.read_column free B e s _ h x)

/-- At the free object, the literal action is identified with Γ of left
multiplication. This is only the degree-zero functoriality of the chosen
geometric identification, not a supplied comparison of all H⁰ classes. -/
def OnRegular : Prop :=
  ∀ a : Module.End T (T × M), s.transport 0
    (G₀.atDeg Q Q 0 (A.cohom Q Q 0 (src.f.onH 0 (coefficient W₀ a)))) =
      F.conjugated e a

omit [Module.Finite T M] in
theorem on_regular (h : F.OnRegular e s src (G₀:=G₀)) :
    F.Coefficients B e s (p.literal src cmp) := by
  intro a
  change s.transport 0 (B.cohom _ _ 0 ((src.f.thenMap (p.endMap Q)).onH 0 _)) = _
  rw [HHBarMap.DGSide.StrictDG.thenMap_H,p.endMap_H]
  have r := p.square Q Q 0 (src.f.onH 0 (coefficient W₀ a))
  refine Eq.trans ?_ (h a)
  exact congrArg (s.transport 0) (Subtype.ext r.symm)

#print axioms marked
#print axioms marked_arrow
#print axioms marked_all
#print axioms marked_class
#print axioms on_regular

end HigherReconstruction.FiniteQuotient.ExactImage
