import HigherReconstruction.HLMarked

/-!
# The actual inverse odd cycle conjugates each displayed idempotent
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
open Odd Fibre
universe u
variable {K P W : Type u} [Field K] [Ring P] [Algebra K P] [Ring W] [Algebra K W]
  {X : Fold K P W}
set_option maxHeartbeats 1400000



namespace Fibre.MF.Models
variable {S : Type u} [CommRing S] [Algebra K S] {f : S} {m n : ℕ}
    {F : MF S f m n} {ι : Type} {σ : Equiv.Perm ι} {z : ι → F.ZE K}
    (T : Models F X) (j : F.Shift K)

def labelUnit : Wˣ := (T.shiftUnit j)⁻¹

theorem labelOdd : (T.labelUnit j).val ∈ X.B := (T.odd.q j.b).property

theorem labelConj (h : F.Marked z σ j) (i : ι) :
    (T.labelUnit j).val * X.i (T.even.q (z i)) * ((T.labelUnit j)⁻¹ : Wˣ).val =
      X.i (T.even.q (z (σ i))) := by
  have e : T.even.q (F.zUU j.b (F.zEU (z i) j.a)) = T.even.q (z (σ i)) :=
    (T.even.eq _ _).mpr (h i)
  rw [←e,T.prodUU,T.prodEU,mul_assoc]
  rfl

theorem labelMove (h : F.Marked z σ j) (i : ι) :
    (T.labelUnit j).val * X.i (T.even.q (z i)) =
      X.i (T.even.q (z (σ i))) * (T.labelUnit j).val := by
  rw [←T.labelConj j h i,mul_assoc _ ((T.labelUnit j)⁻¹ : Wˣ).val,Units.inv_mul,mul_one]

#print axioms labelOdd
#print axioms labelConj
#print axioms labelMove
end Fibre.MF.Models

end HigherReconstruction.D5Contact.Formal.Geometry

