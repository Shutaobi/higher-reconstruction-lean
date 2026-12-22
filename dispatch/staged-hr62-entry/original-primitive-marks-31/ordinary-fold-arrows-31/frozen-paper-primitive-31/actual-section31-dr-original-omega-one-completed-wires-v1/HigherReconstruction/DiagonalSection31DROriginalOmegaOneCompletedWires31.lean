import HigherReconstruction.DiagonalSection31DROriginalOmegaOneTwoSlots31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneWireEquivalences31

/-! The original pair of compatible polynomial tensors is exactly
the actual one-simplex carrier. The odd coordinate has the negative sign
fixed by the old evolution equation, not a newly chosen MC model. -/
noncomputable section
namespace HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.CompletedInterval (Completed)
open scoped TensorProduct
variable {k : Type} [Field k]

abbrev Tower.omegaOldWire31 (G : Tower k) :=
  Completed (k:=k) G.G G.down

namespace Ops
variable [CharZero k] (A : Ops k)

def omegaWireCoords31 :
    (A.D 1).omegaOldWire31 × (A.D 0).omegaOldWire31 ≃ A.Zero 1 :=
  (Equiv.prodCongr
    ((A.D 1).changeEquiv (Line.evenWire31 k))
    ((Equiv.neg ((A.D 0).Limit (Polynomial k))).trans
      ((A.D 0).changeEquiv (Line.oddWire31 k)))).trans
        (A.omegaOneTwoSlots31).symm

theorem omegaWireCoords_even_at31
    (z : (A.D 1).omegaOldWire31 × (A.D 0).omegaOldWire31) (m : ℕ) :
    (A.omegaWireCoords31 z 0).val m = (Line.polyPiece31 k).lTensor ((A.D 1).G m) (z.1.val m) :=
  rfl

theorem omegaWireCoords_odd_at31
    (z : (A.D 1).omegaOldWire31 × (A.D 0).omegaOldWire31) (m : ℕ) :
    (A.omegaWireCoords31 z 1).val m = -((Line.dpolyPiece31 k).lTensor ((A.D 0).G m) (z.2.val m)) := by
  change ((Line.oddWire31 k).toLinearMap.lTensor ((A.D 0).G m)) (-(z.2.val m)) = _
  rw [map_neg]
  rfl

#print axioms omegaWireCoords31
#print axioms omegaWireCoords_even_at31
#print axioms omegaWireCoords_odd_at31
end Ops
end HigherReconstruction.HRForms
end
