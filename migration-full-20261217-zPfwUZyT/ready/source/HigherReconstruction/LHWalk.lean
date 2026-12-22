import HigherReconstruction.LHMiddle

/-! Individual LH choices suffice along a path of arbitrary length.
Backward edges use the same chosen vertex contractions, never an
inverse to the original cochain algebra map. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap COS
open HHBarMap.DGSide
open scoped Classical
universe u
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 3200
variable {k : Type u} [Field k] {X Y : Live k}

variable (h : LHInput k)

def buildWalk {A B : AlgebraDG k} (p : COS.Zigzag A B)
    (ha : Nontrivial (COS.H A 0)) (hb : Nontrivial (COS.H B 0)) :
    Walk (panel h) (X:=⟨A,ha⟩) (Y:=⟨B,hb⟩) p := by
  induction p with
  | nil => exact Walk.nil ⟨A,ha⟩
  | @fwd B C p e ih =>
    let a : Live k := ⟨A,ha⟩
    let b := alongLive a p
    let c : Live k := ⟨C,hb⟩
    exact Walk.fwd (Y:=b) e (ih b.property) (placed h b).up (placed h c).down
  | @bwd B C p e ih =>
    let a : Live k := ⟨A,ha⟩
    let b := alongLive a p
    let c : Live k := ⟨C,hb⟩
    exact Walk.bwd (Y:=b) e (ih b.property) (placed h c).up (placed h b).down

def present (p : COS.Zigzag X.val Y.val) : Walk (panel h) (X:=X) (Y:=Y) p :=
  buildWalk h p X.property Y.property

#print axioms buildWalk
#print axioms present
end HigherReconstruction.HHPrimitive.Anchor.Local
end
