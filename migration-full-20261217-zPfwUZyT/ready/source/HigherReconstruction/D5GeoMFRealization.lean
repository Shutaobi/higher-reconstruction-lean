import HigherReconstruction.D5GeoMFSpecial

/-!
All four squares and both even-multiplier lifts used in the Bockstein
argument arise from endomorphism cochains, without assuming either
cohomology exactness or compatibility of connecting homomorphisms.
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

namespace Models
variable (D : Disk K S T) (P : Models F X) (Q : Models (D.reduce F) Y)

variable {t : R} (ht : P.even.q (F.time D)=t)

def realization (ht : P.even.q (F.time D)=t) : (special D P Q).Realizes t where
  C := F.chain K
  C' := (D.reduce F).chain K
  s := F.short D
  even := P.even
  odd := P.odd
  surfaceEven := Q.even
  surfaceOdd := Q.odd
  toEven x := (dE_apply D P Q x).symm
  toOdd x := by rw [special_odd];exact (dU_apply D P Q x).symm
  timesOdd x := by
    change P.odd.q ((F.times D).cycles x) = X.L t (P.odd.q x)
    rw [F.time_odd,P.prodEU,ht]
  timesEven x := by
    change P.even.q ((F.times D).flip.cycles x) = t*P.even.q x
    rw [F.time_even,P.prodEE,ht]
  act a := by
    obtain ⟨z,rfl⟩ := P.even.onto a
    refine ⟨F.left z,(D.reduce F).left ((F.cut D).flip.cycles z),
      F.left_cut D z,F.left_times D z,?_,?_⟩
    · intro x
      rw [left_odd,Q.prodEU]
      exact congrArg (fun a => Y.L a (Q.odd.q x)) (dE_apply D P Q z).symm
    · intro x
      rw [left_even,P.prodEE]
      rfl

include ht in
theorem odd_exact :
    ∃ (i : (X.B ⧸ LinearMap.range (X.actions.L t)) →ₗ[K] Y.B)
        (p : Y.B →ₗ[K] LinearMap.ker (LinearMap.mul K R t)),
      (∀ a, i ((LinearMap.range (X.actions.L t)).mkQ a)=dU D P Q a) ∧
      Function.Injective i ∧ (∀ x, p x=0 ↔ ∃ y, i y=x) ∧ Function.Surjective p := by
  obtain ⟨i,p,hi,inj,e,onto⟩ := (realization D P Q ht).sequence
  exact ⟨i,p,fun a => (hi a).trans (special_odd D P Q a),inj,e,onto⟩

include ht in
theorem even_kernel (a : R) : dE D P Q a=0 ↔ ∃ b, t*b=a :=
  (realization D P Q ht).ker_even a

end Models

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
