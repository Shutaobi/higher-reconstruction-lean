import HigherReconstruction.D5GeoMFModels
import HigherReconstruction.D5GeoParityEquiv
import HigherReconstruction.D5GeoFoldMultiply

/-! Two computations of the same folded cohomology. The map is
prescribed on representatives in both parities. -/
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
variable {R W W' : Type u} [Ring R] [Algebra K R] [Ring W] [Algebra K W]
    [Ring W'] [Algebra K W'] {F : MF S f m n} {X : Fold K R W} {Y : Fold K R W'}

namespace Models
variable (P : Models F X) (Q : Models F Y) (same : ∀ x, Q.even.q x=P.even.q x)

include same in
theorem identify_left (a : R) (b : X.B) :
    P.odd.equiv Q.odd (X.L a b)=Y.L a (P.odd.equiv Q.odd b) := by
  obtain ⟨x,rfl⟩ := P.even.onto a
  obtain ⟨y,rfl⟩ := P.odd.onto b
  rw [← P.prodEU,Classes.equiv_apply,Q.prodEU,same,Classes.equiv_apply]

include same in
theorem identify_right (a : R) (b : X.B) :
    P.odd.equiv Q.odd (X.D a b)=Y.D a (P.odd.equiv Q.odd b) := by
  obtain ⟨x,rfl⟩ := P.even.onto a
  obtain ⟨y,rfl⟩ := P.odd.onto b
  rw [← P.prodUE,Classes.equiv_apply,Q.prodUE,same,Classes.equiv_apply]

def identify (same : ∀ x, Q.even.q x=P.even.q x) : EvenChange X Y (AlgEquiv.refl : R ≃ₐ[K] R) :=
  EvenChange.form _ (P.odd.equiv Q.odd) (P.identify_left Q same) (P.identify_right Q same)

theorem identify_odd (b : X.B) : (P.identify Q same).ψ b = P.odd.equiv Q.odd b := by
  change EvenChange.assemble (AlgEquiv.refl : R ≃ₐ[K] R) (P.odd.equiv Q.odd) b = _
  simpa only [map_zero,zero_add] using
    EvenChange.assemble_sum (AlgEquiv.refl : R ≃ₐ[K] R) (P.odd.equiv Q.odd) 0 b

theorem identify_product : (P.identify Q same).Products := by
  intro b hb c hc
  obtain ⟨x,hx⟩ := P.odd.onto ⟨b,hb⟩
  obtain ⟨y,hy⟩ := P.odd.onto ⟨c,hc⟩
  rw [← (show (P.odd.q x).val=b from congrArg Subtype.val hx),
      ← (show (P.odd.q y).val=c from congrArg Subtype.val hy),
      P.identify_odd Q same,P.identify_odd Q same,Classes.equiv_apply,Classes.equiv_apply,
      ← P.prodUU,← Q.prodUU,EvenChange.marked,same]
  rfl

def iso (same : ∀ x, Q.even.q x=P.even.q x) : W ≃ₐ[K] W' :=
  (P.identify Q same).algebra (P.identify_product Q same)

theorem iso_even (a : R) : P.iso Q same (X.i a) = Y.i a := (P.identify Q same).marked a
theorem iso_odd (b : X.B) : P.iso Q same b = P.odd.equiv Q.odd b := P.identify_odd Q same b
theorem iso_odd_iff (a : W) : P.iso Q same a ∈ Y.B ↔ a ∈ X.B := (P.identify Q same).odd a
theorem iso_cycle (b : F.ZU K) : P.iso Q same (P.odd.q b).val = (Q.odd.q b).val := by
  rw [iso_odd,Classes.equiv_apply]

end Models

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
