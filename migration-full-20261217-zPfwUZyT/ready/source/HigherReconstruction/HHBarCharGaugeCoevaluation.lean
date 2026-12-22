import HigherReconstruction.HHBarCharGaugeSeries
/-! A coevaluation for a twist is a *strict* unit lift, including
the endpoint differential.  The right endpoint inside the tensor
is suspended: the plus sign on the right below encodes subtraction
of the unsuspended right action. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Gauge
variable {D : RawDG k g} {x y : L k A} {s : ℤ}
set_option maxHeartbeats 800000

variable {W : Prism.Odd D} {E : StrictUnit D} {t : k}

structure Lift (W : Prism.Odd D) (E : StrictUnit D) (t : k) where
  v : V k A
  grade : v ∈ piece k g 0
  unit : aug D v = E.e
  chain : bd D v = -t • (left D W.x v + right D W.x v)

variable [CharZero k] {H : Op k A}
open Valid

def Valid.toLift (h : Valid D W.x H) (E : StrictUnit D) (t : k) (N : ℕ)
    (last : term E H (N+1) = 0) : Lift W E t where
  v := jet E H t N
  grade := h.jet_grade E t N
  unit := h.jet_unit E t N
  chain := h.jet_identity E t N last

#print axioms Valid.toLift
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
