import HigherReconstruction.DiagonalBiactionTarget
import HigherReconstruction.DiagonalRestrictedCharacteristic
import HigherReconstruction.DiagonalEnvelopeQuasi

/-! # An explicit bar-cocycle criterion for the image of characteristic -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open DiagonalRight DiagonalTower DiagonalTensor DiagonalDGA DiagonalWeights
open FormalDiagonalHessian
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {I : Type v} [Fintype I] {p q n t : ℤ}
namespace Biaction
variable {A : DiagonalDGA.Algebra.{u,max u v} k} {D : Cochain.{u,max u v} k} (M : Biaction A D)

open DiagonalMixed DiagonalEnriched
variable {b : I → P k I} {F : P k I}


namespace Coeval
variable {M : Biaction A D} {α : Morphism (RingHom.id k) A (ordinaryAlgebra b)}
  [CharZero k] (z : Coeval M α n) (hb : Splits F b)
  (hi : ∀ n, Function.Injective (α.f.app n))

open DiagonalClasses

def valueAt (u : cycles D 0) : cycles (ordinaryK b) n := by
  refine ⟨z.app (add_zero n) u.val,?_⟩
  change (ordinaryK b).d n (z.app (add_zero n) u.val) = 0
  rw [z.closed,show D.d 0 u.val = 0 from u.property,map_zero,twist_zero]

variable (a : Coeval M α 0)
def chain : Chain D (ordinaryK b) where
  app q := a.app (zero_add q)
  comm q v := a.closed (zero_add q) v

theorem quasi (h : Quasi a.chain) : (a.asNatural hb hi).QuasiIso :=
  fun _ => ⟨h.lift,h.detect⟩

include hi in
set_option maxHeartbeats 700000 in
theorem realize (W : Resolution (diagonalModule hb)) (hα : Quasi α.f)
    (ha : Quasi a.chain) (u : cycles D 0)
    (hu : a.app (zero_add 0) u.val = unitB b) :
    ∃ f : HH hb W n, characteristic hb W n f = cls (ordinaryK b) n (z.valueAt u) :=
  characteristic_of_restricted_resolution hb W (envelopeInclusion α hi)
    (envelopeInclusion_quasi α hi hα) (a.asNatural hb hi) (a.quasi hb hi ha) (z.asCycle hb hi) u hu

#print axioms quasi
#print axioms realize
#check @realize
end Coeval
end Biaction
end
end HigherReconstruction.DiagonalOrdinary
