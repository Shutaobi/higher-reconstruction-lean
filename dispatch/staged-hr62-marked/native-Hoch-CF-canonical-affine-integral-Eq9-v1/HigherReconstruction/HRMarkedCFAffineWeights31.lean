import HigherReconstruction.HRMarkedCFAffineRows31
import HigherReconstruction.DiagonalAngularStarAnalytic

/-! The actual same-chart integral of the gauged graph determinant
equals the original graph weight for any positive affine lift and
its tangent components. The integration functional itself is shared. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {k : Type} [Field k] {b m : ℕ}
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 130000

structure CFAffineLift31 (K : Type z) [Field K] [LinearOrder K] where
  shift : ∀ b m, OpenChart K b m → K
  scale : ∀ b m, OpenChart K b m → K
  positive : ∀ b m x, 0 < scale b m x
  dshift : ∀ b m, OpenChart K b m → Slot b m → K
  dscale : ∀ b m, OpenChart K b m → Slot b m → K

def cfGaugeGraphWeight31 (A : Star.Analytic K k) (L : CFAffineLift31 K) (G : Graph b m) : k :=
  A.scalar (A.chart b m (fun x =>
    (cfGaugeAmbientRows31 (L.shift b m x) (L.scale b m x)
      (L.dshift b m x) (L.dscale b m x) x.val G).det) /
    A.τ ^ Fintype.card (Slot b m))

theorem cfGaugeGraphWeight_eq_original31 (A : Star.Analytic K k) (L : CFAffineLift31 K) (G : Graph b m) :
    cfGaugeGraphWeight31 A L G = (A.volumes b m).weight G := by
  have h : (fun x : OpenChart K b m => (cfGaugeAmbientRows31 (L.shift b m x) (L.scale b m x)
      (L.dshift b m x) (L.dscale b m x) x.val G).det) =
    (fun x => (G.rows x.val).det) := by
    funext x
    exact cfGaugeAmbientDet_eq_original31 _ _ (ne_of_gt (L.positive b m x)) _ _ x.val G
  rw [cfGaugeGraphWeight31,h]
  rfl

#print axioms cfGaugeGraphWeight_eq_original31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
