import HigherReconstruction.HRMarkedCFAffinePropagator31

/-! The underlying graph determinant is literally the original fixed-i
chart row after trivializing the printed positive-affine quotient.
This equality does not rely on the Jacobian of a different section. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000

def cfGaugeAmbientEdge31 (a s da ds : K) (x h : Chart K b m) (i : Fin (b+1)) (t : Vertex b m) : K :=
  dArg (cfAffinePoint31 a s (point x t) - cfAffinePoint31 a s (aerial x i))
    (cfAffineVelocity31 da ds s (point x t) (tangent h t) -
      cfAffineVelocity31 da ds s (aerial x i) (speed h i)) -
  dArg (cfAffinePoint31 a s (point x t) - bar (cfAffinePoint31 a s (aerial x i)))
    (cfAffineVelocity31 da ds s (point x t) (tangent h t) -
      bar (cfAffineVelocity31 da ds s (aerial x i) (speed h i)))

theorem cfGaugeAmbientEdge_restrict31 (a s da ds : K) (hs : s ≠ 0)
    (x h : Chart K b m) (i : Fin (b+1)) (t : Vertex b m) :
    cfGaugeAmbientEdge31 a s da ds x h i t = form x h i t :=
  cfAffinePropagator31 a s da ds hs (aerial x i) (point x t) (speed h i) (tangent h t)

def cfGaugeAmbientRows31 (a s : K) (da ds : Slot b m → K) (x : Chart K b m) (G : Graph b m) :
    Matrix (Slot b m) (Slot b m) K :=
  Matrix.of fun i j => cfGaugeAmbientEdge31 a s (da j) (ds j) x (Pi.single j 1) (G.src i) (G.dst i)

theorem cfGaugeAmbientRows_eq_original31 (a s : K) (hs : s ≠ 0)
    (da ds : Slot b m → K) (x : Chart K b m) (G : Graph b m) :
    cfGaugeAmbientRows31 a s da ds x G = G.rows x := by
  ext i j
  exact cfGaugeAmbientEdge_restrict31 a s (da j) (ds j) hs x (Pi.single j 1) (G.src i) (G.dst i)

theorem cfGaugeAmbientDet_eq_original31 (a s : K) (hs : s ≠ 0)
    (da ds : Slot b m → K) (x : Chart K b m) (G : Graph b m) :
    (cfGaugeAmbientRows31 a s da ds x G).det = (G.rows x).det := by
  rw [cfGaugeAmbientRows_eq_original31 a s hs]

#print axioms cfGaugeAmbientEdge_restrict31
#print axioms cfGaugeAmbientRows_eq_original31
#print axioms cfGaugeAmbientDet_eq_original31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
