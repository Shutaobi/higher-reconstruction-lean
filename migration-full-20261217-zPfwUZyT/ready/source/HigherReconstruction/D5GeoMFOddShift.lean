import HigherReconstruction.D5GeoMFRealization

/-!
An isomorphism of a factorization with its parity shift can be
represented by two closed odd maps whose composites agree with
the identity modulo the even boundaries.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S}
set_option maxHeartbeats 800000

namespace MF
open Odd
variable {R W R' W' : Type u} [Ring R] [Algebra K R] [Ring W] [Algebra K W]
    [Ring R'] [Algebra K R'] [Ring W'] [Algebra K W']
    {F : MF S f m n} {X : Fold K R W} {Y : Fold K R' W'}

structure Shift (F : MF S f m n) (K : Type u) [Field K] [Algebra K S] where
  a : F.ZU K
  b : F.ZU K
  ab : ∃ c : U S m n, F.d c=(F.zUU a b).val-(F.unity K).val
  ba : ∃ c : U S m n, F.d c=(F.zUU b a).val-(F.unity K).val

namespace Models
variable (P : Models F X) (h : F.Shift K)

theorem inv_odd (a b : F.ZU K) (ab : ∃ c : U S m n, F.d c=(F.zUU a b).val-(F.unity K).val) :
    (P.odd.q a).val * (P.odd.q b).val=1 := by
  have e : P.even.q (F.zUU a b)=P.even.q (F.unity K) := (P.even.eq _ _).mpr ab
  rw [← P.prodUU,e,P.one,map_one]

def shiftUnit : Wˣ where
  val := (P.odd.q h.a).val
  inv := (P.odd.q h.b).val
  val_inv := P.inv_odd _ _ h.ab
  inv_val := P.inv_odd _ _ h.ba

theorem shift_odd : (P.shiftUnit h).val ∈ X.B := (P.odd.q h.a).property

end Models

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
