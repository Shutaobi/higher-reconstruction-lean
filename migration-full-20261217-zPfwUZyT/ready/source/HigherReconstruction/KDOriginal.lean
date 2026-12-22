import HigherReconstruction.KCMove
import HigherReconstruction.HHPeriodLiteralSquare

/-!
# Literal comparison target at the free generator

The only comparison hypothesis is Booth's nonpositive cohomology assertion
for the very composite defining Ξ. The target is literally END(f Q).
-/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Strict
open HHPrimitive.COS HHBarMap.DGSide
universe u v
set_option maxHeartbeats 1200000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k : Type u} [Field k] {O U : Type v}
    {C : Cat.{u} O} {D : Cat.{u} U} [Enriched k C] [Enriched k D]
    {A : DG k C} {L : DG k D} {f : O → U} {F : Functor C D f} {Q : O}
    {R : AlgebraDG k} (p : Strict A L F) (src : Edge R (A.endDG Q))

def Comparison : Prop :=
  ∀ i : ℤ, i ≤ 0 → Function.Bijective ((src.f.thenMap (p.endMap Q)).onH i)

def literal (h : p.Comparison src) : Booth R (L.endDG (f Q)) :=
  ⟨src.f.thenMap (p.endMap Q),h⟩

def identityEdge (S : AlgebraDG k) : Edge S S :=
  ⟨StrictDG.ident S.W S.d,StrictDG.quasi_ident S.W S.d⟩

def original (gen : C.Generator Q) (h : p.Comparison src) :
    Presentation (p.literal src h) A L F Q (f Q) :=
  Presentation.of_strict_square (p.literal src h) p src (identityEdge _) gen
    (StrictDG.ext fun _ => rfl)

theorem original_target (gen : C.Generator Q) (h : p.Comparison src) (j : ℤ)
    (a : H (L.endDG (f Q)) j) : (p.original src gen h).target.equiv j a = a := by
  change ((Zigzag.nil _).fwd (identityEdge (L.endDG (f Q)))).equiv j a = a
  rw [Zigzag.equiv_fwd,Zigzag.equiv_nil,LinearEquiv.trans_apply,LinearEquiv.refl_apply,
    Edge.equiv_apply]
  exact StrictDG.ident_H j a

def originalAt (gen : C.Generator Q) (h : p.Comparison src)
    {N : U} (d : D.Iso (f Q) N 0) : Presentation (p.literal src h) A L F Q N :=
  (p.original src gen h).move d

theorem originalAt_arrow (gen : C.Generator Q) (h : p.Comparison src)
    {N : U} (d : D.Iso (f Q) N 0) : (p.originalAt src gen h d).arrow = p := rfl

theorem originalAt_target (gen : C.Generator Q) (h : p.Comparison src)
    {N : U} (d : D.Iso (f Q) N 0) (j : ℤ) (a : H (L.endDG (f Q)) j) :
    L.cohom N N j ((p.originalAt src gen h d).target.equiv j a) =
      d.transport j (L.cohom (f Q) (f Q) j a) := by
  have t := (p.original src gen h).move_target d j a
  rw [p.original_target] at t
  exact t.symm

#print axioms original
#print axioms originalAt
#print axioms originalAt_target
end HigherReconstruction.Periodic.Cat.DG.Strict
