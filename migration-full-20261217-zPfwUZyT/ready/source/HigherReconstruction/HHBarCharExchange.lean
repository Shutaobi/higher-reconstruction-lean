import HigherReconstruction.HHBarCharPerturb

/-!
The odd part of the contraction algebra supercommutes with the
common kernel of the contraction supercommutators, with no
homogeneous or basis hypotheses on the test endomorphism.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.Point
open CompletedDiagonalOperators
variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (e : I → Module.Dual R V) {x W : Ops R V}

def Moves (x z : Ops R V) : Prop :=
  z * (x + parity x) = (x + parity x) * z ∧
  z * (x - parity x) = (x - parity x) * parity z

theorem moves_generator {f : Module.Dual R V} (h : delta (contract f) x = 0) :
    Moves x (contract f) := by
  rw [delta_apply,sub_eq_zero] at h
  have g := congrArg parity h
  rw [map_mul,map_mul,parity_twice,parity_contract,negmul,mulneg,neg_inj] at g
  constructor
  · rw [mul_add,add_mul,h,g,add_comm]
  · rw [mul_sub,sub_mul,parity_contract,h,g,mulneg,mulneg]
    abel

theorem moves_word (h : ∀ i, delta (contract (e i)) x = 0) (v : List I) :
    Moves x (mono e v) := by
  induction v with
  | nil =>
    rw [mono_nil]
    simp [Moves]
  | cons i v ih =>
    have a := moves_generator (h i)
    rw [mono_cons]
    exact ⟨by rw [mul_assoc,ih.1,← mul_assoc,a.1,mul_assoc],
      by rw [mul_assoc,ih.2,← mul_assoc,a.2,mul_assoc,map_mul]⟩

theorem moves (h : ∀ i, delta (contract (e i)) x = 0) {m : ℕ} (hw : W ∈ E e m) :
    Moves x W := by
  induction hw using Submodule.span_induction with
  | mem _ g => obtain ⟨w,_,rfl⟩ := g; exact moves_word e h w
  | zero => simp [Moves]
  | add a b _ _ ha hb =>
    exact ⟨by rw [add_mul,mul_add _ a b,ha.1,hb.1],
      by rw [add_mul,map_add,mul_add,ha.2,hb.2]⟩
  | smul a _ _ hx =>
    exact ⟨by rw [smul_mul_assoc,mul_smul_comm,hx.1],
      by rw [smul_mul_assoc,map_smul,mul_smul_comm,hx.2]⟩

theorem odd_moves (two : IsUnit (2 : R)) (h : ∀ i, delta (contract (e i)) x = 0)
    {m : ℕ} (hw : W ∈ E e m) (odd : parity W = -W) : delta W x = 0 := by
  obtain ⟨a,b⟩ := moves e h hw
  rw [odd,mulneg] at b
  apply two.smul_eq_zero.mp
  rw [two_smul,delta_apply]
  calc
    _ = W * (x + parity x) + W * (x - parity x) - (parity x * W + parity x * W) := by
      rw [mul_add,mul_sub]; abel
    _ = 0 := by rw [a,b,add_mul,sub_mul]; abel

#print axioms odd_moves
end HigherReconstruction.Characteristic.Point
