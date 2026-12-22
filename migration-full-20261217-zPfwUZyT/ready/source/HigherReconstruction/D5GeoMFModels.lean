import HigherReconstruction.D5GeoMFLeft
import HigherReconstruction.D5GeoMFCycleCut
import HigherReconstruction.D5GeoParityDescend

/-!
A marked matrix-factorization presentation is data on **one** fibre:
the ordinary and shifted morphism classes, intertwining composition.
The reduction map between fibres is not an input.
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

structure Models (F : MF S f m n) (X : Fold K R W) where
  even : Classes (F.chain K).flip R
  odd : Classes (F.chain K) X.B
  one : even.q (F.unity K)=1
  prodEE : ∀ a b, even.q (F.zEE a b)=even.q a * even.q b
  prodEU : ∀ a b, odd.q (F.zEU a b)=X.L (even.q a) (odd.q b)
  prodUE : ∀ a b, odd.q (F.zUE a b)=X.D (even.q b) (odd.q a)
  prodUU : ∀ a b, X.i (even.q (F.zUU a b))=(odd.q a).val*(odd.q b).val

namespace Models
variable (D : Disk K S T) (P : Models F X) (Q : Models (D.reduce F) Y)

def dE : R →ₗ[K] R' := (F.cut D).flip.descend P.even Q.even
def dU : X.B →ₗ[K] Y.B := (F.cut D).descend P.odd Q.odd

theorem dE_apply (x : F.ZE K) :
    dE D P Q (P.even.q x) = Q.even.q ((F.cut D).flip.cycles x) :=
  Morph.descend_apply _ _ _ _

theorem dU_apply (x : F.ZU K) :
    dU D P Q (P.odd.q x) = Q.odd.q ((F.cut D).cycles x) :=
  Morph.descend_apply _ _ _ _

theorem dE_one : dE D P Q 1=1 := by
  rw [← P.one,dE_apply,F.cut_unity,Q.one]

theorem dE_mul (a b : R) : dE D P Q (a*b)=dE D P Q a * dE D P Q b := by
  obtain ⟨x,rfl⟩ := P.even.onto a
  obtain ⟨y,rfl⟩ := P.even.onto b
  rw [← P.prodEE,dE_apply,F.cut_zEE,Q.prodEE,dE_apply,dE_apply]

theorem dU_left (a : R) (b : X.B) : dU D P Q (X.L a b)=Y.L (dE D P Q a) (dU D P Q b) := by
  obtain ⟨x,rfl⟩ := P.even.onto a
  obtain ⟨y,rfl⟩ := P.odd.onto b
  rw [← P.prodEU,dU_apply,F.cut_zEU,Q.prodEU,dE_apply,dU_apply]

theorem dU_right (a : R) (b : X.B) : dU D P Q (X.D a b)=Y.D (dE D P Q a) (dU D P Q b) := by
  obtain ⟨x,rfl⟩ := P.even.onto a
  obtain ⟨y,rfl⟩ := P.odd.onto b
  rw [← P.prodUE,dU_apply,F.cut_zUE,Q.prodUE,dE_apply,dU_apply]

theorem dU_mul (a b : X.B) :
    ∃ c, X.i c=a.val*b.val ∧ Y.i (dE D P Q c)=(dU D P Q a).val*(dU D P Q b).val := by
  obtain ⟨x,rfl⟩ := P.odd.onto a
  obtain ⟨y,rfl⟩ := P.odd.onto b
  refine ⟨_,P.prodUU x y,?_⟩
  rw [dE_apply,F.cut_zUU,Q.prodUU,dU_apply,dU_apply]

end Models

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
