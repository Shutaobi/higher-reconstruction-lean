
import HigherReconstruction.MoserCyclicComplete
noncomputable section
namespace HigherReconstruction.Moser.CyclicComplete
open InverseLimit PCTensor Topology Filter
open scoped Classical
universe u
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 220000
variable {k X : Type u} [Field k] (w : X → ℕ)

def pick (n : ℕ) (x : Neck (k:=k) w n) : Piece (k:=k) w n :=
  Classical.choose ((LinearMap.ker (tracePiece w n)).mkQ_surjective x)

@[simp] theorem pick_class (n : ℕ) (x : Neck (k:=k) w n) : neckProj w n (pick w n x) = x :=
  Classical.choose_spec ((LinearMap.ker (tracePiece w n)).mkQ_surjective x)

end HigherReconstruction.Moser.CyclicComplete

