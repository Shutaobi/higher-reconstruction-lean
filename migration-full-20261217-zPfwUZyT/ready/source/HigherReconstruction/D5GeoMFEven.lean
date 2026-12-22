import HigherReconstruction.D5GeoMFLeibniz

/-! An identification of the ordinary stable endomorphism algebra alone. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S}
set_option maxHeartbeats 800000

namespace MF

structure Even (F : MF S f m n) (K R : Type u) [Field K] [Algebra K S]
    [Ring R] [Algebra K R] where
  classes : Classes (F.chain K).flip R
  one : classes.q (F.unity K)=1
  mul : ∀ a b, classes.q (F.zEE a b)=classes.q a * classes.q b

variable {R R' : Type u} [Ring R] [Algebra K R] [Ring R'] [Algebra K R']
    {F : MF S f m n} (E : F.Even K R) (φ : R ≃ₐ[K] R')

def Even.transport : F.Even K R' where
  classes := {
    q := φ.toLinearMap.comp E.classes.q
    onto := φ.surjective.comp E.classes.onto
    zero := fun x => (map_eq_zero_iff φ φ.injective).trans (E.classes.zero x) }
  one := by change φ (E.classes.q (F.unity K))=1;rw [E.one,map_one]
  mul a b := by
    change φ (E.classes.q (F.zEE a b))=φ (E.classes.q a) * φ (E.classes.q b)
    rw [E.mul,map_mul]

theorem Even.transport_apply (x : F.ZE K) : (E.transport φ).classes.q x=φ (E.classes.q x) := rfl

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
