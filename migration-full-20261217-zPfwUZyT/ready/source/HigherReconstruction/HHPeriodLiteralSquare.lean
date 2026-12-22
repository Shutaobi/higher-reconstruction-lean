import HigherReconstruction.HHPeriodPresentation
import HigherReconstruction.HHPeriodToThick
/-! # Actual strict Booth square at the selected free generator
This is the thin chain-level adapter for the same-arrow hypothesis.
It does not construct the chosen Booth or endomorphism comparison arrows. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Presentation
open HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.HHBarMap.DGSide
universe u v
variable {k : Type u} [Field k] {O U : Type v}
    {C : Cat.{u} O} {D : Cat.{u} U} [Enriched k C] [Enriched k D]
    {A : DG k C} {L : DG k D} {f : O → U} {F : Functor C D f} {Q : O}
    {B S : AlgebraDG k} (b : Booth B S) (p : DG.Strict A L F)
    (src : Edge B (A.endDG Q)) (tgt : Edge S (L.endDG (f Q)))
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 235000
set_option maxRecDepth 5000

theorem refl_transport (i : ℤ) (x : D.W (f Q) (f Q) i) :
    (Iso.refl D (f Q)).transport i x = x := by
  apply Subtype.ext
  change D.mul (D.mul (D.one (f Q)) x.val) (D.one (f Q)) = x.val
  rw [D.one_mul,D.mul_one]

/-- A commutative square of strict dg maps, on the literal end complexes
at Q and f Q, implies the previously separate cohomology square. -/
theorem same_arrow
    (eq : src.f.thenMap (p.endMap Q) = b.xi.thenMap tgt.f)
    (i : ℤ) (x : H B i) :
    F.atDeg Q Q i (A.cohom Q Q i (src.f.onH i x)) =
      L.cohom (f Q) (f Q) i (tgt.f.onH i (b.xi.onH i x)) := by
  have h := congrArg (fun t => t.onH i x) eq
  change (src.f.thenMap (p.endMap Q)).onH i x = (b.xi.thenMap tgt.f).onH i x at h
  rw [StrictDG.thenMap_H,StrictDG.thenMap_H,p.endMap_H] at h
  exact Subtype.ext ((p.square Q Q i (src.f.onH i x)).trans (congrArg Subtype.val
    (congrArg (L.cohom (f Q) (f Q) i) h)))

def of_strict_square (generator : C.Generator Q)
    (eq : src.f.thenMap (p.endMap Q) = b.xi.thenMap tgt.f) :
    Presentation b A L F Q (f Q) where
  generator := generator
  arrow := p
  iso := Iso.refl D (f Q)
  source := (Zigzag.nil B).fwd src
  target := (Zigzag.nil S).fwd tgt
  square i x := by
    rw [refl_transport,Zigzag.equiv_fwd,Zigzag.equiv_fwd,Zigzag.equiv_nil,Zigzag.equiv_nil]
    simp only [LinearEquiv.trans_apply,LinearEquiv.refl_apply,Edge.equiv_apply]
    exact same_arrow b p src tgt eq i x

theorem of_strict_square_arrow (generator : C.Generator Q)
    (eq : src.f.thenMap (p.endMap Q) = b.xi.thenMap tgt.f) :
    (of_strict_square b p src tgt generator eq).arrow = p := rfl

#print axioms same_arrow
#print axioms of_strict_square
#print axioms of_strict_square_arrow
end HigherReconstruction.Periodic.Cat.DG.Presentation

