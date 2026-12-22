import HigherReconstruction.LDForward

/-! Only the chosen live path requires transfer data, not all dg
algebras. A backward arrow uses the same forward transfer in its own
direction; inversion is by the existing bar traversal, not a strict
inverse to a quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation HHBarMap COS
open ContactDescent.Small ContactDescent.Small.SelectedCells HHBarMap.DGSide
open scoped Classical
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {X Y : Live k}

variable (F : ∀ X : Live k, Frame X)
inductive Walk : {X Y : Live k} → Zigzag X.val Y.val → Type (u+1)
  | nil (X : Live k) : Walk (X:=X) (Y:=X) (Zigzag.nil X.val)
  | fwd {X Y Z : Live k} {p : Zigzag X.val Y.val} (e : Edge Y.val Z.val)
      (h : Walk (X:=X) (Y:=Y) p) {P : Coordinates Y} {R : Coordinates Z}
      (U : Up P (F Y)) (V : Down R (F Z)) :
      Walk (X:=X) (Y:=Z) (p.fwd e)
  | bwd {X Y Z : Live k} {p : Zigzag X.val Y.val} (e : Edge Z.val Y.val)
      (h : Walk (X:=X) (Y:=Y) p) {P : Coordinates Z} {R : Coordinates Y}
      (U : Up P (F Z)) (V : Down R (F Y)) :
      Walk (X:=X) (Y:=Z) (p.bwd e)

variable {F} {p : Zigzag X.val Y.val}
def Walk.steps (w : Walk F (X:=X) (Y:=Y) p) :
    Transfers F (X:=X) (Y:=Y) p := by
  induction w with
  | nil => exact .nil _
  | fwd e _ U V ih => exact .fwd e ih (forwardMove (F:=F) e U V)
  | bwd e _ U V ih => exact .bwd e ih (forwardMove (F:=F) e U V)

structure Ends (Q : Frame X) (S : Frame Y) (p : Zigzag X.val Y.val) where
  family : ∀ Z : Live k, Frame Z
  steps : Walk family (X:=X) (Y:=Y) p
  domain : Coordinates X
  codomain : Coordinates Y
  start : Up domain Q
  enter : Down domain (family X)
  leave : Up codomain (family Y)
  stop : Down codomain S

variable {Q : Frame X} {S : Frame Y}

def Ends.result (h : Ends Q S p) : Typed Q S p :=
  between h.steps.steps (localPort h.start h.enter) (localPort h.leave h.stop)

theorem Ends.named (h : Ends Q S p) (j : Q.I) (n : ℤ) :
    S.mark (h.result.f [j]) n = p.equiv n (Q.mark (Finsupp.single j 1) n) :=
  named_column h.steps.steps (localPort h.start h.enter) (localPort h.leave h.stop) j n

#print axioms Walk
#print axioms Walk.steps
#print axioms Ends
#print axioms Ends.result
#print axioms Ends.named
end HigherReconstruction.HHPrimitive.Anchor.Local
end
