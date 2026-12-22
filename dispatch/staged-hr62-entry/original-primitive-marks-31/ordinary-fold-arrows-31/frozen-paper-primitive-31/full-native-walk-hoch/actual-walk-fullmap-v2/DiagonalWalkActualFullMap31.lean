import HigherReconstruction.DiagonalWalkActualModel31
import HigherReconstruction.DiagonalWalkTransfer

/-! The actual strict cohomological restriction packages into the
legacy FullMap interface, with literally the original cochain,
bracket, unit and same-axis class. Bijectivity is a distinct theorem. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk DiagonalClasses DiagonalTower
universe u v w t s l
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {A : L.Embedding M}
variable (Q : ActualWalkBracket31 L) (P : ActualWalkBracket31 M) (q : Total A)
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 150000

def actualWalkPullLift31 (r : ℤ) :
    ULift.{l} (H (actualWalkHochschild31 M) r) →ₗ[k] ULift.{s} (H (actualWalkHochschild31 L) r) where
  toFun x := ULift.up.{s} (actualWalkPullH31 q r x.down)
  map_add' x y := congrArg (fun a => ULift.up.{s} a) (map_add (actualWalkPullH31 q r) x.down y.down)
  map_smul' c x := congrArg (fun a => ULift.up.{s} a) (map_smul (actualWalkPullH31 q r) c x.down)

def actualWalkTransfer31 :
    Transfer (actualWalkValues31.{u,v,t,l} P) (actualWalkValues31.{u,v,w,s} Q) where
  run p := actualWalkPullLift31 q (p+1)
  one := congrArg (fun a : H (actualWalkHochschild31 L) 0 => ULift.up.{s} a) (actualWalkUnit31_restrict A q)
  bracket p q' x y := congrArg (fun a : H (actualWalkHochschild31 L) (p+q'+1) => ULift.up.{s} a)
    (actualWalkPullH31_bracket Q P q x.down y.down)

def actualWalkFullMap31 :
    FullMap A q (actualWalkModel31.{u,v,w,s} Q) (actualWalkModel31.{u,v,t,l} P) where
  run := actualWalkTransfer31 Q P q
  induces c := congrArg (fun a : H (actualWalkHochschild31 L) 0 => ULift.up.{s} a)
    (actualWalkPullH31_literal q c)

theorem actualWalkPullLift31_bij (r : ℤ) (h : Function.Bijective (actualWalkPullH31 q r)) :
    Function.Bijective (actualWalkPullLift31.{u,v,w,t,s,l} q r) := by
  constructor
  · intro a b e
    apply ULift.ext
    exact h.injective (congrArg (fun a : ULift.{s} (H (actualWalkHochschild31 L) r) => a.down) e)
  · intro a
    obtain ⟨b,hb⟩ := h.surjective a.down
    exact ⟨ULift.up.{l} b,ULift.ext hb⟩

theorem actualWalkFullMap31_bij (h : ∀ r, Function.Bijective (actualWalkPullH31 q r)) :
    (actualWalkFullMap31.{u,v,w,t,s,l} Q P q).run.Bij := by
  intro p
  exact actualWalkPullLift31_bij.{u,v,w,t,s,l} q (p+1) (h (p+1))

#print axioms actualWalkTransfer31
#print axioms actualWalkFullMap31
#print axioms actualWalkFullMap31_bij
end HigherReconstruction.PointRecovery.Morita.Hoch
end
