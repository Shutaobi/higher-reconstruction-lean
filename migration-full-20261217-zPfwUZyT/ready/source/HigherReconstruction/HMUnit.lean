import HigherReconstruction.HMModels
import HigherReconstruction.HMRows
import HigherReconstruction.D5GeoOddShift
import HigherReconstruction.FWFinite

/-!
# A marked odd unit fixes the bivalent idempotent itself, not just its conjugacy class
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
open Odd Fibre
universe u
variable {K P W : Type u} [Field K] [Ring P] [Algebra K P] [Ring W] [Algebra K W]
  {X : Fold K P W}
set_option maxHeartbeats 1400000



namespace Moment.MOV
variable {D : Diagram (0 : Weyl.Vec K) P} {σ : Equiv.Perm V}

theorem odd_arm (p : Transfer.Presented D) (h : Hilbert D)
    (v : Wˣ) (odd : v.val ∈ X.B)
    (move : ∀ i, v.val * X.i (D.E i) = X.i (D.E (σ i)) * v.val) : Arm σ := by
  letI := Transfer.Length.finite p
  have one : ∑ i, D.E i=1 := by
    simpa [Fin.sum_univ_succ,add_assoc] using
      (show D.E 0 + D.E 1 + D.E 2 + D.E 3 + D.E 4 = 1 from p.one)
  obtain ⟨α,e⟩ := X.shift v odd
  apply marked_arm h one α
  intro i
  apply X.inj
  have d := (e (D.E i)).trans (move i)
  simpa only [mul_assoc,Units.mul_inv v,mul_one] using congrArg (· * (v⁻¹ : Wˣ).val) d

theorem marked_unit {S : Type u} [CommRing S] [Algebra K S] {f : S} {m n : ℕ}
    {F : MF S f m n} {z : V → F.ZE K} (T : MF.Models F X)
    (p : Transfer.Presented D) (h : Hilbert D)
    (j : F.Shift K) (q : F.Marked z σ j) (hz : ∀ i, T.even.q (z i) = D.E i) :
    let v := T.labelUnit j
    Arm σ ∧ v.val ∈ X.B ∧
      (∀ i, v.val * X.i (D.E i) = X.i (D.E (σ i)) * v.val) ∧
      X.i (D.E 1) * v.val = v.val * X.i (D.E 1) ∧
      ∀ y ∈ X.B, ∃ a : P, X.i a * v.val = y := by
  let v := T.labelUnit j
  have move (i : V) : v.val * X.i (D.E i) = X.i (D.E (σ i)) * v.val := by
    rw [←hz,←hz]
    exact T.labelMove j q i
  have arm := odd_arm p h v (T.labelOdd j) move
  have c := move 1
  rw [arm.2.1] at c
  exact ⟨arm,T.labelOdd j,move,c.symm,fun _ a => X.odd_coordinates v (T.labelOdd j) a⟩

#print axioms odd_arm
#print axioms marked_unit
end Moment.MOV

end HigherReconstruction.D5Contact.Formal.Geometry

